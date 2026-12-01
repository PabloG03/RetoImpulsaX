#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
informe_licitaciones.py
=======================

Segunda fase del flujo de licitaciones TI. Lee la carpeta generada por
`licitaciones_ti.py` (p. ej. `output_2026_11_24/`), extrae el texto de los
pliegos descargados y genera un informe de 4 bloques por licitación:

    Datos básicos · Qué piden · Cuánto pagan · Baremo · Cierre

Reglas de extracción
--------------------
* Los datos se toman literalmente de los pliegos (PCAP/PPT), del anuncio y de
  los metadatos estructurados del feed oficial (entrada_feed.xml).
* Si un dato no aparece literal pero se deduce con seguridad de otros datos,
  se deduce y se muestra el cálculo entre paréntesis.
* Si no consta ni puede deducirse con seguridad: "No consta en los pliegos".

Filtro
------
* Publicación exacta en la fecha objetivo (por defecto 24/11/2026).
* Importe sin IVA < 70.000 € (o verificable como inferior).
* Temática de desarrollo web, software o IA. Las dudosas se marcan con
  "(Revisar encaje)" y los falsos positivos claros se descartan (aparecen en
  un anexo del informe con el motivo).

Modo
----
* Extracción heurística local (regex), sin coste ni red.

Uso
---
    python informe_licitaciones.py
    python informe_licitaciones.py --base output_2026_11_24 --limit 5 -v

Dependencias (recomendadas):
    pip install pdfplumber pypdf
DOCX, ODT, HTML y ZIP se leen con la librería estándar. Para .doc antiguos se
usa `antiword` o `catdoc` si están instalados. Los PDF escaneados (sin capa de
texto) se señalan como aviso: necesitarían OCR.
"""

from __future__ import annotations

import argparse
import calendar
import hashlib
import io
import json
import logging
import re
import shutil
import subprocess
import sys
import unicodedata
import xml.etree.ElementTree as ET
import zipfile
from collections import Counter
from dataclasses import asdict, dataclass, field
from datetime import date, datetime, timedelta
from html.parser import HTMLParser
from pathlib import Path
from typing import Iterator, Optional

try:
    import pdfplumber  # type: ignore
except ImportError:  # pragma: no cover
    pdfplumber = None
try:
    from pypdf import PdfReader  # type: ignore
except ImportError:  # pragma: no cover
    PdfReader = None

LOG = logging.getLogger("informe")

NO_CONSTA = "No consta en los pliegos"
REVISAR = "(Revisar encaje)"

VALIDA, DUDOSA, DESCARTADA = "valida", "dudosa", "descartada"

# Orden de prioridad de las fuentes documentales
PRIORIDAD_TIPOS = ("PCAP", "ANUNCIO", "FICHA", "PPT", "OTRO")

# --------------------------------------------------------------------------- #
# Utilidades de texto
# --------------------------------------------------------------------------- #


def clean_text(text: str) -> str:
    """Normaliza el texto extraído (ligaduras, guiones de corte, espacios)."""
    text = unicodedata.normalize("NFKC", text or "")
    text = text.replace("\xa0", " ").replace("\u00ad", "").replace("\r", "\n")
    text = re.sub(r"(\w)-\n(\w)", r"\1\2", text)
    text = re.sub(r"[ \t\f\v]+", " ", text)
    text = re.sub(r" *\n *", "\n", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


def fold(text: str) -> str:
    """Minúsculas sin tildes conservando la longitud (posiciones alineadas)."""
    out = []
    for ch in text:
        base = "".join(
            c for c in unicodedata.normalize("NFD", ch) if not unicodedata.combining(c)
        )
        low = (base or ch).lower()
        out.append(low[0] if low else ch)
    return "".join(out)


def one_line(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def cut(text: str, n: int) -> str:
    text = one_line(text)
    if len(text) <= n:
        return text
    text = text[:n].rsplit(" ", 1)[0].rstrip(",;:-–")
    return text + "…"


SENT_SPLIT = re.compile(
    r"(?<=[.;:!?])\s+(?=[A-ZÁÉÍÓÚÑ¿¡(«\"0-9•\-])"           # fin de frase
    r"|(?<=[A-ZÁÉÍÓÚÑ0-9)])[ \t]*\n\s*(?=[A-ZÁÉÍÓÚÑ¿¡(«\"•\-])"  # tras línea de encabezado
    r"|\n[ \t]*\n"                                          # párrafo
    r"|\n(?=\s*(?:[-•·▪◦*]|\d{1,2}(?:\.\d+)*[.)\-]\s|[a-z]\)\s))"   # viñetas / numeración
)


def sentence_spans(text: str) -> list[tuple[int, int]]:
    spans, pos = [], 0
    for m in SENT_SPLIT.finditer(text):
        if m.start() > pos:
            spans.append((pos, m.start()))
        pos = m.end()
    if pos < len(text):
        spans.append((pos, len(text)))
    return spans


def sentences(text: str) -> list[str]:
    out = []
    for s, e in sentence_spans(text):
        t = one_line(text[s:e])
        if t:
            out.append(t)
    return out


def is_heading(s: str) -> bool:
    s = s.strip()
    if re.match(r"^(?:\d{1,2}(?:\.\d+)*|[A-Z]|[IVX]{1,4})[.)\-]?\s*$", s):
        return True
    letters = [ch for ch in s if ch.isalpha()]
    if letters and len(s) < 90 and sum(ch.isupper() for ch in letters) / len(letters) > 0.7:
        return True
    return bool(re.match(r"^\d{1,2}(?:\.\d+)*[.)\-]?\s+\S.{0,70}$", s)) and not s.endswith(".")


def strip_numbering(s: str) -> str:
    return re.sub(r"^\s*(?:\d{1,2}(?:\.\d+)*[.)\-]?|[a-z]\)|[-•·▪◦*])\s+", "", s)


def sentence_around(text: str, start: int, end: int, maxlen: int = 400) -> str:
    """Frase que contiene el tramo [start, end)."""
    w0 = max(0, start - maxlen)
    win = text[w0: end + maxlen]
    for s, e in sentence_spans(win):
        if s <= start - w0 < e or s < end - w0 <= e:
            return cut(text[w0 + s: w0 + e], maxlen)
    return cut(text[start:end + 200], maxlen)


def first_sentences(text: str, n: int, min_len: int = 15) -> list[str]:
    """Primeras n frases útiles, deteniéndose en el siguiente encabezado."""
    out = []
    for s in sentences(text):
        if is_heading(s):
            if out:
                break
            continue
        if len(s) >= min_len:
            out.append(strip_numbering(s))
        if len(out) >= n:
            break
    return out


def md_cell(text: str) -> str:
    return one_line(str(text)).replace("|", "\\|")


def fmt_eur(x: float) -> str:
    s = f"{x:,.2f}"
    return s.replace(",", "X").replace(".", ",").replace("X", ".") + " €"


def fmt_num(x: float) -> str:
    return f"{x:g}".replace(".", ",")


def fmt_date(d: date) -> str:
    return d.strftime("%d/%m/%Y")


NUM_WORDS = {
    "un": 1, "uno": 1, "una": 1, "dos": 2, "tres": 3, "cuatro": 4, "cinco": 5,
    "seis": 6, "siete": 7, "ocho": 8, "nueve": 9, "diez": 10, "once": 11,
    "doce": 12, "trece": 13, "catorce": 14, "quince": 15, "dieciseis": 16,
    "diecisiete": 17, "dieciocho": 18, "diecinueve": 19, "veinte": 20,
    "veintiuno": 21, "veintidos": 22, "veintitres": 23, "veinticuatro": 24,
    "veinticinco": 25, "treinta": 30, "treinta y seis": 36,
    "cuarenta y cinco": 45, "cuarenta y ocho": 48, "sesenta": 60,
}
NUMW = "|".join(sorted(map(re.escape, NUM_WORDS), key=len, reverse=True))


def to_int(s: str) -> Optional[int]:
    s = s.strip()
    if s.isdigit():
        return int(s)
    return NUM_WORDS.get(s)


# Formas singular/plural por clave de unidad
UNIT_FORMS = {
    "m": ("mes", "meses"), "a": ("año", "años"), "an": ("anualidad", "anualidades"),
    "s": ("semana", "semanas"), "d": ("día", "días"), "dn": ("día natural", "días naturales"),
    "dh": ("día hábil", "días hábiles"),
}
UNIT_FORM_KEY = {  # unidad tal como aparece en el texto plegado -> clave de forma
    "meses": "m", "mes": "m", "anos": "a", "ano": "a", "anualidades": "an",
    "anualidad": "an", "semanas": "s", "semana": "s", "dias naturales": "dn",
    "dias habiles": "dh", "dias": "d",
}
UNIT_KEY = {  # unidad común para sumar duración + prórrogas
    "meses": "m", "mes": "m", "anos": "a", "ano": "a", "anualidades": "a",
    "anualidad": "a", "semanas": "s", "semana": "s", "dias naturales": "d",
    "dias habiles": "dh", "dias": "d",
}


def fmt_dur(n: int, unit: str) -> str:
    """'1 año', '2 años', '1 día hábil'… (unit: texto plegado o clave de forma)."""
    key = UNIT_FORM_KEY.get(unit, unit)
    singular, plural = UNIT_FORMS[key]
    return f"{n} {singular if n == 1 else plural}"


DUR_RE = re.compile(
    rf"\b({NUMW}|\d{{1,3}})\s*(?:\(\s*\d{{1,3}}\s*\)\s*)?"
    r"(meses|mes|anualidades|anualidad|anos|ano|semanas|semana|"
    r"dias naturales|dias habiles|dias)\b"
)

MESES = {
    "enero": 1, "febrero": 2, "marzo": 3, "abril": 4, "mayo": 5, "junio": 6,
    "julio": 7, "agosto": 8, "septiembre": 9, "setiembre": 9, "octubre": 10,
    "noviembre": 11, "diciembre": 12,
}
DATE_NUM_RE = re.compile(r"\b(\d{1,2})[/.\-](\d{1,2})[/.\-](\d{4})\b")
DATE_TXT_RE = re.compile(rf"\b(\d{{1,2}}) de ({'|'.join(MESES)}) (?:de|del) (\d{{4}})\b")
TIME_RE = re.compile(
    r"\b([01]?\d|2[0-3])[:.,]([0-5]\d)\s*(?:h\b|horas|hrs|h\.)?|\b([01]?\d|2[0-3])\s*(?:h\b|horas)"
)

MONEY_RE = re.compile(
    r"(?<![\d.,])("
    r"\d{1,3}(?:\.\d{3})+(?:,\d{1,2})?"  # 45.000,00
    r"|\d{1,3}(?:,\d{3})+\.\d{1,2}"       # 45,000.00
    r"|\d+,\d{1,2}"                       # 45000,00
    r"|\d{3,}"                            # 45000
    r")\s*(?:€|euros?\b|eur\b)"
)


def parse_money(s: str) -> Optional[float]:
    s = s.replace(" ", "")
    try:
        if re.fullmatch(r"\d{1,3}(?:,\d{3})+\.\d{1,2}", s):
            return float(s.replace(",", ""))
        return float(s.replace(".", "").replace(",", "."))
    except ValueError:
        return None


def find_dates(folded: str) -> list[tuple[date, int, int]]:
    out = []
    for m in DATE_NUM_RE.finditer(folded):
        try:
            out.append((date(int(m.group(3)), int(m.group(2)), int(m.group(1))),
                        m.start(), m.end()))
        except ValueError:
            pass
    for m in DATE_TXT_RE.finditer(folded):
        try:
            out.append((date(int(m.group(3)), MESES[m.group(2)], int(m.group(1))),
                        m.start(), m.end()))
        except ValueError:
            pass
    return sorted(out, key=lambda x: x[1])


def find_time(folded: str) -> Optional[str]:
    m = TIME_RE.search(folded)
    if not m:
        return None
    if m.group(1):
        return f"{int(m.group(1)):02d}:{m.group(2)}"
    return f"{int(m.group(3)):02d}:00"


# --------------------------------------------------------------------------- #
# Extracción de texto por formato
# --------------------------------------------------------------------------- #


class _HTMLText(HTMLParser):
    SKIP = {"script", "style", "noscript"}
    BLOCK = {"p", "div", "br", "li", "tr", "h1", "h2", "h3", "h4", "h5", "h6",
             "table", "section", "article", "dt", "dd", "ul", "ol"}

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.parts: list[str] = []
        self.skip = 0

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self.skip += 1
        elif tag in self.BLOCK:
            self.parts.append("\n")
        elif tag in ("td", "th"):
            self.parts.append(" | ")

    def handle_endtag(self, tag):
        if tag in self.SKIP and self.skip:
            self.skip -= 1
        elif tag in self.BLOCK:
            self.parts.append("\n")

    def handle_data(self, data):
        if not self.skip:
            self.parts.append(data)


def decode_bytes(data: bytes) -> str:
    m = re.search(rb"charset=[\"']?([A-Za-z0-9_\-]+)", data[:3000])
    encodings = ([m.group(1).decode("ascii", "ignore")] if m else []) + ["utf-8", "cp1252"]
    for enc in encodings:
        try:
            return data.decode(enc)
        except (UnicodeDecodeError, LookupError):
            continue
    return data.decode("utf-8", errors="replace")


def html_text(data: bytes) -> str:
    parser = _HTMLText()
    try:
        parser.feed(decode_bytes(data))
    except Exception as e:  # HTML roto: nos quedamos con lo leído
        LOG.debug("HTML malformado: %s", e)
    return "".join(parser.parts)


def pdf_text(data: bytes, max_pages: int) -> tuple[str, Optional[str]]:
    candidates: list[str] = []
    n_pages = 0
    if pdfplumber is not None:
        try:
            with pdfplumber.open(io.BytesIO(data)) as pdf:
                n_pages = len(pdf.pages)
                candidates.append("\n".join(
                    (p.extract_text() or "") for p in pdf.pages[:max_pages]))
        except Exception as e:
            LOG.debug("pdfplumber falló: %s", e)
    if PdfReader is not None and (not candidates or len(candidates[-1].strip()) < 500):
        try:
            reader = PdfReader(io.BytesIO(data))
            n_pages = n_pages or len(reader.pages)
            candidates.append("\n".join(
                (p.extract_text() or "") for p in reader.pages[:max_pages]))
        except Exception as e:
            LOG.debug("pypdf falló: %s", e)
    if shutil.which("pdftotext") and (not candidates or max(map(len, candidates)) < 500):
        try:
            r = subprocess.run(["pdftotext", "-layout", "-l", str(max_pages), "-", "-"],
                               input=data, capture_output=True, timeout=180)
            candidates.append(r.stdout.decode("utf-8", errors="replace"))
        except Exception as e:
            LOG.debug("pdftotext falló: %s", e)
    if not candidates:
        return "", "sin librería PDF disponible (pip install pdfplumber pypdf)"
    best = max(candidates, key=lambda s: len(s.strip()))
    warn = None
    if len(best.strip()) < 80 * max(1, min(n_pages or 1, max_pages)):
        warn = "PDF sin apenas texto: posiblemente escaneado (requiere OCR)"
    if n_pages > max_pages:
        warn = (warn + "; " if warn else "") + f"leídas solo {max_pages} de {n_pages} páginas"
    return best, warn


W_NS = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"


def docx_text(data: bytes) -> str:
    """DOCX con librería estándar, respetando el orden de párrafos y tablas."""
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        root = ET.fromstring(z.read("word/document.xml"))
    body = root.find(W_NS + "body")
    if body is None:
        return ""

    def ptext(p: ET.Element) -> str:
        out = []
        for el in p.iter():
            if el.tag == W_NS + "t" and el.text:
                out.append(el.text)
            elif el.tag in (W_NS + "tab", W_NS + "br"):
                out.append(" ")
        return "".join(out)

    lines = []
    for el in body:
        if el.tag == W_NS + "p":
            lines.append(ptext(el))
        elif el.tag == W_NS + "tbl":
            for tr in el.iter(W_NS + "tr"):
                cells = [" ".join(ptext(p) for p in tc.iter(W_NS + "p")).strip()
                         for tc in tr.findall(W_NS + "tc")]
                lines.append(" | ".join(c for c in cells if c))
    return "\n".join(lines)


def odt_text(data: bytes) -> str:
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        root = ET.fromstring(z.read("content.xml"))
    lines = []
    for el in root.iter():
        tag = el.tag.rsplit("}", 1)[-1]
        if tag in ("p", "h"):
            lines.append("".join(el.itertext()))
    return "\n".join(lines)


def rtf_text(data: bytes) -> str:
    s = data.decode("latin-1", errors="replace")
    s = re.sub(r"\\'([0-9a-fA-F]{2})", lambda m: bytes.fromhex(m.group(1)).decode("cp1252", "replace"), s)
    s = re.sub(r"\\par[d]?\b", "\n", s)
    s = re.sub(r"\\[a-zA-Z]+-?\d* ?|[{}]", "", s)
    return s


def doc_text(data: bytes) -> tuple[str, Optional[str]]:
    for tool in ("antiword", "catdoc"):
        if shutil.which(tool):
            try:
                r = subprocess.run([tool, "-"], input=data, capture_output=True, timeout=120)
                if r.stdout.strip():
                    return r.stdout.decode("utf-8", errors="replace"), None
            except Exception as e:
                LOG.debug("%s falló: %s", tool, e)
    return "", "formato .doc antiguo: instala antiword o catdoc para leerlo"


def sniff_ext(name: str, data: bytes) -> str:
    ext = Path(name).suffix.lower()
    head = data[:8]
    if head.startswith(b"%PDF"):
        return ".pdf"
    if head.startswith(b"PK"):
        if ext in (".docx", ".odt", ".xlsx", ".pptx"):
            return ext
        try:
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                names = z.namelist()
            if "word/document.xml" in names:
                return ".docx"
            if "content.xml" in names and "mimetype" in names:
                return ".odt"
        except zipfile.BadZipFile:
            pass
        return ".zip"
    if head.startswith(b"\xd0\xcf\x11\xe0"):
        return ".doc"
    if head.startswith(b"{\\rtf"):
        return ".rtf"
    if ext in (".html", ".htm", ".xml", ".txt"):
        return ext
    if b"<html" in data[:2000].lower() or b"<!doctype" in data[:200].lower():
        return ".html"
    return ext


def extract_any(name: str, data: bytes, max_pages: int, depth: int = 0
                ) -> list[tuple[str, str, Optional[str]]]:
    """Devuelve [(nombre, texto, aviso)]; un ZIP puede producir varios."""
    ext = sniff_ext(name, data)
    try:
        if ext == ".pdf":
            txt, warn = pdf_text(data, max_pages)
            return [(name, txt, warn)]
        if ext == ".docx":
            return [(name, docx_text(data), None)]
        if ext == ".odt":
            return [(name, odt_text(data), None)]
        if ext in (".html", ".htm"):
            return [(name, html_text(data), None)]
        if ext == ".rtf":
            return [(name, rtf_text(data), None)]
        if ext == ".doc":
            txt, warn = doc_text(data)
            return [(name, txt, warn)]
        if ext == ".txt":
            return [(name, decode_bytes(data), None)]
        if ext == ".zip":
            if depth >= 2:
                return [(name, "", "ZIP anidado demasiado profundo")]
            out = []
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                for info in z.infolist():
                    if info.is_dir() or info.file_size > 60 * 2**20:
                        continue
                    member = info.filename
                    if Path(member).suffix.lower() not in (
                            ".pdf", ".docx", ".odt", ".html", ".htm", ".doc",
                            ".rtf", ".txt", ".zip"):
                        continue
                    out += extract_any(f"{name}::{member}", z.read(info), max_pages, depth + 1)
            return out or [(name, "", "ZIP sin documentos legibles")]
    except Exception as e:
        return [(name, "", f"error leyendo {ext or 'fichero'}: {e}")]
    return [(name, "", f"formato no soportado ({ext or 'desconocido'})")]


# --------------------------------------------------------------------------- #
# Documentos y corpus
# --------------------------------------------------------------------------- #


@dataclass
class Part:
    tipo: str
    nombre: str
    text: str
    folded: str


@dataclass
class Hit:
    part: Part
    m: re.Match

    def after(self, n: int) -> tuple[str, str]:
        e = self.m.end()
        return self.part.text[e:e + n], self.part.folded[e:e + n]


class Corpus:
    def __init__(self, parts: list[Part]):
        self.parts = parts

    def iter(self, tipos: Optional[tuple[str, ...]] = None) -> Iterator[Part]:
        if tipos is None:
            yield from self.parts
            return
        for t in tipos:
            for p in self.parts:
                if p.tipo == t:
                    yield p

    def finditer(self, pattern: str, tipos: Optional[tuple[str, ...]] = None) -> Iterator[Hit]:
        rx = re.compile(pattern)
        for p in self.iter(tipos):
            for m in rx.finditer(p.folded):
                yield Hit(p, m)

    def has(self, tipo: str) -> bool:
        return any(p.tipo == tipo and p.text.strip() for p in self.parts)


TIPO_NAME_RE = re.compile(r"(?:^|_)(?:FICHA_)?(PCAP|PPT|ANUNCIO|ANEXO|GENERAL|DOC)(?:_|$)")


def classify_doc(name: str, text: str, hint: str = "") -> str:
    base = Path(name.split("::")[-1]).name
    m = TIPO_NAME_RE.search(Path(name.split("::")[0]).name)
    tag = (hint or (m.group(1) if m else "")).upper().replace("FICHA_", "")
    head = fold(text[:5000])
    is_pcap = bool(re.search(
        r"clausulas administrativas|condiciones administrativas|cuadro (?:resumen|de caracteristicas)", head))
    is_ppt = bool(re.search(r"prescripciones tecnicas|pliego tecnico|condiciones tecnicas", head))
    fname = fold(base)
    if is_pcap and not is_ppt:
        return "PCAP"
    if is_ppt and not is_pcap:
        return "PPT"
    if tag in ("PCAP", "PPT"):
        return tag
    if is_pcap:
        return "PCAP"
    if re.search(r"pcap|administrativ|clausulas", fname):
        return "PCAP"
    if re.search(r"\bppt\b|_ppt|tecnic|prescripciones", fname):
        return "PPT"
    if tag == "ANUNCIO" or re.search(r"anuncio de licitacion", head):
        return "ANUNCIO"
    if tag == "GENERAL" and Path(base).suffix.lower() in (".html", ".htm"):
        return "ANUNCIO"
    return "OTRO"


@dataclass
class DocInfo:
    nombre: str
    tipo: str
    caracteres: int
    aviso: Optional[str] = None


def load_documents(folder: Path, base: Path, meta: dict, max_pages: int
                   ) -> tuple[Corpus, list[DocInfo]]:
    """Lee documentos de metadata.json y de la carpeta documentos/ (sin duplicar)."""
    files: list[tuple[Path, str]] = []
    seen_paths: set[Path] = set()
    for d in meta.get("documentos", []) or []:
        rl = d.get("ruta_local")
        if rl:
            p = (base / rl).resolve()
            if p.exists() and p not in seen_paths:
                files.append((p, d.get("tipo", "")))
                seen_paths.add(p)
    doc_dir = folder / "documentos"
    if doc_dir.is_dir():
        for p in sorted(doc_dir.iterdir()):
            if p.is_file() and not p.name.endswith(".part") and p.resolve() not in seen_paths:
                files.append((p.resolve(), ""))
                seen_paths.add(p.resolve())
    ficha = folder / "ficha.html"
    if ficha.exists():
        files.append((ficha, "FICHA"))

    parts: list[Part] = []
    infos: list[DocInfo] = []
    seen_hash: set[str] = set()
    for path, hint in files:
        try:
            data = path.read_bytes()
        except OSError as e:
            infos.append(DocInfo(path.name, "?", 0, f"no se pudo leer: {e}"))
            continue
        digest = hashlib.sha1(data).hexdigest()
        if digest in seen_hash:
            infos.append(DocInfo(path.name, "duplicado", 0, "mismo contenido que otro documento"))
            continue
        seen_hash.add(digest)
        for name, txt, warn in extract_any(path.name, data, max_pages):
            txt = clean_text(txt)
            tipo = "FICHA" if hint == "FICHA" else classify_doc(name, txt, hint)
            infos.append(DocInfo(name, tipo, len(txt), warn))
            if txt:
                parts.append(Part(tipo, name, txt, fold(txt)))
    parts.sort(key=lambda p: PRIORIDAD_TIPOS.index(p.tipo) if p.tipo in PRIORIDAD_TIPOS else 99)
    return Corpus(parts), infos


# --------------------------------------------------------------------------- #
# Metadatos estructurados del feed (CODICE)
# --------------------------------------------------------------------------- #


def _ln(tag) -> str:
    return tag.rsplit("}", 1)[-1] if isinstance(tag, str) else ""


def _child(el, name):
    if el is None:
        return None
    for c in el:
        if _ln(c.tag) == name:
            return c
    return None


def _children(el, name):
    return [] if el is None else [c for c in el if _ln(c.tag) == name]


def _path(el, *names):
    for n in names:
        el = _child(el, n)
        if el is None:
            return None
    return el


def _text(el, *names) -> Optional[str]:
    node = _path(el, *names) if names else el
    return node.text.strip() if node is not None and node.text and node.text.strip() else None


FEED_UNITS = {"MON": "meses", "ANN": "anos", "DAY": "dias", "WEE": "semanas"}
SUBMISSION_CODES = {"1": "Electrónica", "2": "Manual", "3": "Manual y/o electrónica"}


@dataclass
class FeedInfo:
    duracion: Optional[tuple[int, str]] = None  # (n, unidad folded)
    inicio: Optional[date] = None
    fin: Optional[date] = None
    prorroga_txt: Optional[str] = None
    cierre_fecha: Optional[date] = None
    cierre_hora: Optional[str] = None
    presentacion: Optional[str] = None
    criterios: list[dict] = field(default_factory=list)
    importe_sin_iva: Optional[float] = None
    importe_con_iva: Optional[float] = None


def _pdate(s: Optional[str]) -> Optional[date]:
    try:
        return date.fromisoformat(s[:10]) if s else None
    except ValueError:
        return None


def parse_feed(path: Path) -> FeedInfo:
    fi = FeedInfo()
    if not path.exists():
        return fi
    try:
        root = ET.parse(path).getroot()
    except ET.ParseError as e:
        LOG.debug("entrada_feed.xml no parseable: %s", e)
        return fi
    cfs = root if _ln(root.tag) == "ContractFolderStatus" else _child(root, "ContractFolderStatus")
    if cfs is None:
        return fi
    pp = _child(cfs, "ProcurementProject")
    budget = _child(pp, "BudgetAmount")
    for attr, tag in (("importe_sin_iva", "TaxExclusiveAmount"), ("importe_con_iva", "TotalAmount")):
        try:
            v = float(_text(budget, tag) or "")
            if v > 0:
                setattr(fi, attr, v)
        except ValueError:
            pass

    period = _child(pp, "PlannedPeriod")
    dm = _child(period, "DurationMeasure")
    if dm is not None and dm.text:
        try:
            n = int(float(dm.text.strip()))
            unit = FEED_UNITS.get(dm.get("unitCode", ""), "")
            if n > 0 and unit:
                fi.duracion = (n, unit)
        except ValueError:
            pass
    fi.inicio = _pdate(_text(period, "StartDate"))
    fi.fin = _pdate(_text(period, "EndDate"))

    ext = _child(pp, "ContractExtension")
    if ext is not None:
        txt = " ".join(t for t in (
            _text(ext, "OptionsDescription"),
            _text(ext, "OptionValidityPeriod", "Description"),
        ) if t)
        fi.prorroga_txt = txt or None

    tp = _child(cfs, "TenderingProcess")
    dl = _child(tp, "TenderSubmissionDeadlinePeriod")
    fi.cierre_fecha = _pdate(_text(dl, "EndDate"))
    et = _text(dl, "EndTime")
    if et:
        fi.cierre_hora = et[:5]
    code = _text(tp, "SubmissionMethodCode")
    if code:
        fi.presentacion = SUBMISSION_CODES.get(code, f"código {code}")

    def criteria_from(tt, prefix=""):
        for at in _children(tt, "AwardingTerms"):
            for ac in _children(at, "AwardingCriteria"):
                desc = _text(ac, "Description")
                if not desc:
                    continue
                fi.criterios.append({
                    "criterio": prefix + desc,
                    "peso": _text(ac, "WeightNumeric"),
                    "tipo": _text(ac, "AwardingCriteriaTypeCode") or "",
                })

    criteria_from(_child(cfs, "TenderingTerms"))
    for lot in _children(cfs, "ProcurementProjectLot"):
        lot_id = _text(lot, "ID") or "?"
        criteria_from(_child(lot, "TenderingTerms"), f"Lote {lot_id}: ")
    return fi


# --------------------------------------------------------------------------- #
# Clasificación temática
# --------------------------------------------------------------------------- #

TEMA_FUERTE = [
    r"desarrollo (?:web|de (?:software|aplicacion|aplicaciones|(?:una |la |un |el |los |las )?"
    r"(?:plataforma|aplicacion|app|portal|web|pagina web|sitio web|herramienta|sistema|programa)))",
    r"\bsoftware\b", r"aplicaci(?:on|ones) (?:web|movil|moviles|informaticas?)",
    r"\bapps?\b", r"paginas? web", r"sitios? web", r"portal(?:es)? web",
    r"\bweb (?:municipal|corporativa|institucional|turistica|oficial|del ayuntamiento)",
    r"inteligencia artificial", r"machine learning|aprendizaje automatico|deep learning|"
    r"aprendizaje profundo|redes? neuronales?",
    r"chatbot|asistente virtual|asistente conversacional", r"\bllm\b|modelos? de lenguaje|ia generativa",
    r"big data|ciencia de datos|data science|analitica de datos|business intelligence|cuadros? de mando",
    r"plataforma (?:digital|web|tecnologica|online|informatica|de gestion|de tramitacion)",
    r"\bsaas\b|licencias? (?:de )?(?:uso )?(?:de )?(?:software|programas?)|"
    r"suscripcion (?:a|de) (?:la |una )?(?:plataforma|software|herramienta)",
    r"mantenimiento (?:evolutivo|correctivo|adaptativo|preventivo)?\s?(?:y (?:soporte|evolutivo) )?"
    r"(?:de |del )(?:la |el |los |las )?(?:aplicaci|plataforma|software|portal|web|pagina|"
    r"sistemas? (?:de informacion|informatico)|programa)",
    r"gestor de contenidos|\bcms\b|wordpress|drupal|joomla", r"sistemas? de informacion",
    r"programacion informatica|programador", r"\bapis?\b|interoperabilidad",
    r"\berp\b|\bcrm\b", r"transformacion digital", r"automatizacion (?:de procesos|robotica)|\brpa\b",
    r"vision artificial|reconocimiento (?:de voz|facial|optico de caracteres)",
]
TEMA_DEBIL = [
    r"\bweb\b", r"\bportal\b", r"\bplataforma\b", r"\bdigital(?:es|izacion)?\b",
    r"informatic", r"\bdatos\b", r"aplicacion(?:es)?\b", r"sede electronica",
    r"ciberseguridad", r"\bnube\b|\bcloud\b|hosting|alojamiento web", r"tecnologic", r"\bintranet\b",
]
TEMA_NEGATIVO = [
    r"suministro (?:de |del )?(?:\w+ ){0,3}(?:equipos?|ordenadores?|portatiles?|impresoras?|tablets?|"
    r"pantallas?|monitores?|material informatico|hardware|consumibles?|servidores?|perifericos?)",
    r"\b(?:telefonia|lineas? moviles?|fibra optica|conectividad|cableado|centralita|radioenlaces?|"
    r"red(?:es)? de (?:comunicaciones|telecomunicaciones))\b",
    r"\b(?:limpieza|vigilancia|seguridad privada|jardineria|catering|comedor escolar|mudanzas?)\b",
    r"delegado de proteccion de datos|\bdpd\b|\bdpo\b",
    r"toma de datos|topografi", r"plataforma (?:elevadora|logistica|de carga)",
    r"portal(?:es)? (?:de|del) (?:edificio|vivienda|acceso)",
    r"aplicacion de (?:productos|tratamientos|fitosanitarios|herbicidas|pintura|abonos|biocidas)",
    r"\bobras? de\b", r"videovigilancia|camaras de seguridad",
    r"campana (?:de comunicacion|publicitaria)|inserciones? publicitarias?|publicidad institucional",
    r"fotocopiadoras?|reprografia", r"mantenimiento de (?:equipos|ascensores|instalaciones|climatizacion)",
]
CPV_FUERTE = ("48", "7221", "7222", "7223", "7224", "7225", "7226", "72413", "72212")
CPV_DEBIL = ("72",)
CPV_NEGATIVO = ("302", "3123", "3212", "3232", "45", "6421", "7270", "7272")


def clasificar_tema(meta: dict, objeto: str) -> tuple[str, str, dict]:
    raw = " ".join(x for x in (meta.get("titulo"), meta.get("descripcion"), objeto) if x)
    txt = fold(raw)
    # Frases de trámite que aparecen en todos los pliegos y no indican temática
    txt_pos = re.sub(r"plataforma de contratacion[\w ]{0,40}|sede electronica (?:de|del)[\w ]{0,40}|"
                     r"proteccion de datos(?: personales| de caracter personal)?", " ", txt)
    fuertes = [p for p in TEMA_FUERTE if re.search(p, txt_pos)]
    if re.search(r"\bIA\b|\bI\.A\.", raw):
        fuertes.append("IA")
    debiles = [p for p in TEMA_DEBIL if re.search(p, txt_pos)]
    negativos = [p for p in TEMA_NEGATIVO if re.search(p, txt)]
    cpvs = [str(c) for c in (meta.get("cpv") or [])]
    if isinstance(meta.get("cpv"), str):
        cpvs = [c.strip() for c in meta["cpv"].split("|")]
    if any(c.startswith(CPV_FUERTE) for c in cpvs):
        fuertes.append("CPV software/TI")
    elif any(c.startswith(CPV_DEBIL) for c in cpvs):
        debiles.append("CPV 72 genérico")
    if any(c.startswith(CPV_NEGATIVO) for c in cpvs):
        negativos.append("CPV de hardware/obras/telecomunicaciones")
    if fold(meta.get("tipo_contrato") or "") == "obras":
        negativos.append("contrato de obras")

    senales = {"fuertes": fuertes, "debiles": debiles, "negativas": negativos}
    if fuertes and not negativos:
        return VALIDA, "temática TI clara", senales
    if fuertes and negativos:
        return DUDOSA, "temática TI mezclada con indicios de hardware/otros servicios", senales
    if negativos:
        return DESCARTADA, "falso positivo temático (hardware, telecomunicaciones u otro objeto)", senales
    if debiles:
        return DUDOSA, "solo coincidencias temáticas genéricas", senales
    return DESCARTADA, "sin relación con desarrollo web, software o IA", senales


# --------------------------------------------------------------------------- #
# Extractores de campos (heurísticos)
# --------------------------------------------------------------------------- #

BOILER = re.compile(r"\.{4,}|\bindice\b|ley 9/2017|real decreto|de conformidad con lo|"
                    r"\bcpv\b|nomenclatura|vocabulario comun|directiva")

WORD_RE = re.compile(r"[A-Za-zÁÉÍÓÚÜÑáéíóúüñ]+")


def mostly_upper(s: str) -> bool:
    letters = [ch for ch in s if ch.isalpha()]
    return bool(letters) and sum(ch.isupper() for ch in letters) / len(letters) > 0.7


def sentence_case(s: str) -> str:
    """Pasa a minúsculas un texto en MAYÚSCULAS y capitaliza la primera letra."""
    s = s.strip()
    if mostly_upper(s):
        s = s.lower()
    for i, ch in enumerate(s):
        if ch.isalpha():
            return s[:i] + ch.upper() + s[i + 1:]
    return s


def es_descriptiva(s: str, min_words: int = 5) -> bool:
    """Descarta nombres de entidad, títulos de apartado y fragmentos sin contenido."""
    if is_heading(s):
        return False
    words = WORD_RE.findall(s)
    if len(words) < min_words:
        return False
    if mostly_upper(s) and len(words) < 8:
        return False
    largas = [w for w in words if len(w) > 3]
    if largas and sum(w[0].isupper() for w in largas) / len(largas) > 0.6 and not mostly_upper(s):
        return False  # Title Case: "Ciudad de las Artes y las Ciencias"
    return True


def extraer_objeto(c: Corpus, meta: dict) -> tuple[str, str]:
    """Qué piden: objeto + alcance resumido (3-4 líneas)."""
    objeto = ""
    fuente = ""
    rx = (r"objeto del (?:presente )?(?:contrato|pliego|servicio|suministro|expediente)|"
          r"(?:^|\n)\s*(?:\d+[.\-)]?\s*)?objeto\s*(?:[:.\-]|\n)")
    ajeno = re.compile(r"presupuesto|\biva\b|\bigic\b|forma de pago|prorroga|plazo de|importe|"
                       r"euros|€|garantia|solvencia|criterios? de|documentacion")
    for h in c.finditer(rx, ("PCAP", "PPT", "ANUNCIO", "FICHA")):
        seg, _ = h.after(1500)
        seg = re.sub(r"^[\s:.\-–—|0-9]+", "", seg)
        merged: list[str] = []
        for s in first_sentences(seg, 8, min_len=1):
            if merged and not merged[-1].rstrip().endswith((".", ";", ":", "!", "?")):
                merged[-1] = merged[-1].rstrip() + " " + s
            else:
                merged.append(s)
        sents = [sentence_case(s) for s in merged
                 if es_descriptiva(s) and not BOILER.search(fold(s)) and not ajeno.search(fold(s))]
        if not sents or len(sents[0]) < 30:
            continue
        acc: list[str] = []
        for s in sents:
            acc.append(s)
            if len(" ".join(acc)) >= 260 or len(acc) >= 3:
                break
        objeto = sentence_case(cut(" ".join(acc), 420))
        fuente = h.part.tipo
        break

    items: list[str] = []
    scope_rx = (r"alcance(?: de los trabajos| del (?:contrato|servicio|proyecto))?|trabajos a realizar|"
                r"tareas a realizar|descripcion de los (?:trabajos|servicios)|servicios a prestar|"
                r"funcionalidades|requisitos funcionales|prestaciones (?:a realizar|del contrato)")
    for h in c.finditer(scope_rx, ("PPT", "PCAP")):
        seg, _ = h.after(1800)
        for line in seg.split("\n"):
            m = re.match(r"^\s*(?:[-•·▪◦*]|[a-z]\)|\d{1,2}[.)]|[ivx]{1,4}\))\s+(.{8,})", line)
            if m:
                raw_item = m.group(1).strip().rstrip(".;:")
                if (es_descriptiva(raw_item, 3) and not BOILER.search(fold(raw_item))
                        and not ajeno.search(fold(raw_item))):
                    items.append(sentence_case(cut(raw_item, 80)))
            if len(items) >= 4:
                break
        if items:
            break

    if objeto:
        texto = objeto if objeto.endswith((".", "…")) else objeto + "."
        if items:
            texto += " Trabajos: " + "; ".join(i.rstrip(".…") for i in items) + "."
        return cut(texto, 650), fuente
    base = meta.get("descripcion") or meta.get("titulo") or ""
    if base:
        return cut(f"Según los metadatos del anuncio: {sentence_case(base)}", 500), "metadatos"
    return NO_CONSTA, ""


def tipo_impuesto(c: Corpus) -> Optional[tuple[str, float]]:
    """Tipo de IVA/IGIC/IPSI indicado en los pliegos (el más repetido)."""
    cnt: Counter = Counter()
    for h in c.finditer(r"\b(iva|igic|ipsi)\b[^\n%]{0,45}?\b(\d{1,2}(?:,\d{1,2})?)\s*(?:%|por ciento)",
                        ("PCAP", "ANUNCIO", "FICHA", "PPT")):
        rate = float(h.m.group(2).replace(",", "."))
        if 0 < rate <= 25:
            cnt[(h.m.group(1).upper(), rate)] += 1
    return cnt.most_common(1)[0][0] if cnt else None


def importes_pliego(c: Corpus) -> tuple[Optional[float], Optional[float], str]:
    sin = con = None
    fuente = ""
    rx = (r"presupuesto base de licitacion|importe (?:total |maximo )?de (?:la )?licitacion|"
          r"presupuesto (?:de licitacion|maximo|del contrato)|importe del contrato")
    for h in c.finditer(rx, ("PCAP", "ANUNCIO", "FICHA", "PPT")):
        _, seg = h.after(450)
        for mm in MONEY_RE.finditer(seg):
            val = parse_money(mm.group(1))
            if not val or val < 100:
                continue
            ctx = seg[max(0, mm.start() - 55): mm.end() + 45]
            if re.search(r"sin iva|iva excluido|excluido (?:el )?iva|sin igic|igic excluido|"
                         r"base imponible|sin impuestos|impuestos excluidos|\bneto\b", ctx):
                sin = sin or val
            elif re.search(r"iva incluido|con iva|incluido (?:el )?iva|igic incluido|con igic|"
                           r"impuestos incluidos|\btotal\b", ctx):
                con = con or val
            fuente = fuente or h.part.tipo
        if sin and con:
            break
    return sin, con, fuente


@dataclass
class Importes:
    sin_iva: str = NO_CONSTA
    con_iva: str = NO_CONSTA
    sin_valor: Optional[float] = None
    con_valor: Optional[float] = None
    fuente: str = ""


def extraer_importes(meta: dict, feed: FeedInfo, c: Corpus) -> Importes:
    imp = Importes()
    sin = meta.get("importe_sin_iva") or feed.importe_sin_iva
    con = meta.get("importe_con_iva") or feed.importe_con_iva
    sin = sin if isinstance(sin, (int, float)) and sin > 0 else None
    con = con if isinstance(con, (int, float)) and con > 0 else None
    fuentes = ["metadatos"] if (sin or con) else []
    if not sin or not con:
        ps, pc, pf = importes_pliego(c)
        if not sin and ps:
            sin = ps
            fuentes.append(pf)
        if not con and pc:
            con = pc
            fuentes.append(pf)
    tax = tipo_impuesto(c)
    imp.fuente = "+".join(dict.fromkeys(f for f in fuentes if f))

    if sin:
        imp.sin_iva, imp.sin_valor = fmt_eur(sin), sin
    if con:
        imp.con_iva, imp.con_valor = fmt_eur(con), con
    if sin and con and con >= sin:
        rate = round((con / sin - 1) * 100, 2)
        if tax and abs(tax[1] - rate) > 0.05:
            imp.con_iva += f" (atención: equivale a un {fmt_num(rate)} % sobre la base y el pliego cita {tax[0]} {fmt_num(tax[1])} %)"
    elif sin and not con and tax:
        val = sin * (1 + tax[1] / 100)
        imp.con_iva = (f"{fmt_eur(val)} (deducido: {fmt_eur(sin)} × {fmt_num(1 + tax[1] / 100)}; "
                       f"{tax[0]} {fmt_num(tax[1])} % indicado en el pliego)")
        imp.con_valor = val
    elif con and not sin and tax:
        val = con / (1 + tax[1] / 100)
        imp.sin_iva = (f"{fmt_eur(val)} (deducido: {fmt_eur(con)} ÷ {fmt_num(1 + tax[1] / 100)}; "
                       f"{tax[0]} {fmt_num(tax[1])} % indicado en el pliego)")
        imp.sin_valor = val
    if tax and tax[0] != "IVA" and con:
        imp.con_iva += f" [impuesto aplicable: {tax[0]}]"
    return imp


def add_months(d: date, k: int) -> date:
    y = d.year + (d.month - 1 + k) // 12
    m = (d.month - 1 + k) % 12 + 1
    return date(y, m, min(d.day, calendar.monthrange(y, m)[1]))


def duracion_por_fechas(ini: date, fin: date) -> tuple[str, Optional[tuple[int, str]]]:
    """Duración a partir de un rango de fechas (ambas incluidas), sin redondeos engañosos."""
    dias = (fin - ini).days + 1
    rango = f"del {fmt_date(ini)} al {fmt_date(fin)}"
    for k in range(1, 121):
        limite = add_months(ini, k) - timedelta(days=1)
        if limite == fin:
            completos = f"{fmt_dur(k, 'm')} {'completo' if k == 1 else 'completos'}"
            if k % 12 == 0:
                return f"{fmt_dur(k // 12, 'a')} (deducido: {rango} = {completos})", (k // 12, "a")
            return f"{fmt_dur(k, 'm')} (deducido: {rango} = {completos})", (k, "m")
        if limite > fin:
            break
    if dias < 25:
        return f"{fmt_dur(dias, 'd')} (deducido: {rango} = {fmt_dur(dias, 'd')})", (dias, "d")
    meses = round(dias / 30.44, 1)
    if dias < 60:
        return (f"{fmt_dur(dias, 'd')} (deducido: {rango} = {fmt_dur(dias, 'd')} ≈ "
                f"{fmt_num(meses)} meses)"), (dias, "d")
    return (f"{fmt_num(meses)} meses aprox. (deducido: {rango} = {fmt_dur(dias, 'd')} ÷ 30,44)"), None


def extraer_duracion(feed: FeedInfo, c: Corpus) -> tuple[str, Optional[tuple[int, str]], str]:
    if feed.duracion:
        n, u = feed.duracion
        return fmt_dur(n, u), (n, UNIT_KEY[u]), "metadatos"
    if feed.inicio and feed.fin and feed.fin >= feed.inicio:
        txt, dur = duracion_por_fechas(feed.inicio, feed.fin)
        return txt, dur, "metadatos"
    rx = (r"plazo (?:total )?de ejecucion|duracion (?:del contrato|inicial|de los trabajos|"
          r"del servicio|del suministro|prevista)|plazo de duracion|plazo de vigencia|"
          r"vigencia del contrato|plazo de (?:entrega|prestacion)")
    for h in c.finditer(rx, ("PCAP", "ANUNCIO", "FICHA", "PPT")):
        _, seg = h.after(300)
        dm = DUR_RE.search(seg)
        if dm and "prorroga" not in seg[:dm.start()]:
            n = to_int(dm.group(1))
            u = dm.group(2)
            if n:
                return fmt_dur(n, u), (n, UNIT_KEY[u]), h.part.tipo
        dates = find_dates(seg[:160])
        mh = re.search(r"hasta el", seg[:160])
        if mh and dates:
            return f"Hasta el {fmt_date(dates[0][0])}", None, h.part.tipo
    return NO_CONSTA, None, ""


NO_PRORROGA = re.compile(
    r"no (?:se )?(?:preve|preven|admite|admiten|contempla|contemplan|permite|permiten|establece|"
    r"establecen|podra|podran|cabe|caben|habra|existe|existen|esta prevista|estan previstas|"
    r"es prorrogable|sera prorrogable|se prorrogara)[^.]{0,50}prorroga|"
    r"sin (?:posibilidad de )?prorroga|no prorrogable|improrrogable|"
    r"prorrogas?\s*(?:[:.\-|]|\(si/no\))?\s*no\b|no se prorrogara"
)


def extraer_prorrogas(feed: FeedInfo, c: Corpus, dur: Optional[tuple[int, str]]
                      ) -> tuple[str, str]:
    def con_total(n: int, u: str, texto: str) -> str:
        if dur:
            dn, du = dur
            if u == "a" and du == "m":
                n, u = n * 12, "m"
            elif u == "m" and du == "a":
                dn, du = dn * 12, "m"
            if du == u:
                texto += f" (duración máxima con prórrogas: {dn} + {n} = {fmt_dur(dn + n, u)})"
        return texto

    if feed.prorroga_txt:
        f = fold(feed.prorroga_txt)
        if NO_PRORROGA.search(f):
            return "No se prevén prórrogas", "metadatos"
        dm = DUR_RE.search(f)
        txt = cut(feed.prorroga_txt, 220)
        if dm and to_int(dm.group(1)):
            return con_total(to_int(dm.group(1)), UNIT_KEY[dm.group(2)], f"Sí: {txt}"), "metadatos"
        return txt, "metadatos"

    first_sentence = ""
    first_tipo = ""
    for i, h in enumerate(c.finditer(r"prorroga|prorrogable", ("PCAP", "ANUNCIO", "FICHA", "PPT"))):
        if i > 25:
            break
        p = h.part
        sent = sentence_around(p.text, h.m.start(), h.m.end(), 300)
        sf = fold(sent)
        near = p.folded[max(0, h.m.start() - 80): h.m.end() + 120]
        if NO_PRORROGA.search(near) or NO_PRORROGA.search(sf):
            return "No se prevén prórrogas", p.tipo
        ms = re.search(r"prorrogas?\s*[:.\-|]?\s*si\b", near)
        dm = DUR_RE.search(sf)
        if dm and to_int(dm.group(1)) and (ms or re.search(r"prorrogar|prorrogable|prorroga(?:s)? de|por (?:un|una|dos)", sf)):
            n, u = to_int(dm.group(1)), dm.group(2)
            return con_total(n, UNIT_KEY[u], f"Sí, {fmt_dur(n, u)} («{cut(sent, 200)}»)"), p.tipo
        if not first_sentence and len(sent) > 25 and not is_heading(sent):
            first_sentence, first_tipo = sent, p.tipo
    if first_sentence:
        return f"«{cut(first_sentence, 240)}»", first_tipo
    return NO_CONSTA, ""


PAGO_COND = re.compile(
    r"mensual|bimestral|trimestral|semestral|anual|periodicidad|unico pago|pago unico|una sola vez|"
    r"a la finalizacion|finalizad[oa]s?|a la entrega|recepcion|conformidad|\bhitos?\b|certificaci|"
    r"transferencia|abonos? a cuenta|pagos? parciales|parcialmente|"
    r"\b(?:30|treinta|sesenta|60)\s*dias|plazo (?:de|para el) (?:pago|abono)|dentro de los|"
    r"previa (?:presentacion de (?:la |las )?)?facturas?|facturas? (?:mensual|trimestral|conformada|"
    r"electronica|correspondiente)|presentacion de (?:la |las )?facturas?|expedicion de (?:la )?factura|"
    r"\bfases\b|\bmeses\b|\banos\b|mediante (?:factura|pago)|\bse abonara|\bse pagara|"
    r"el pago se (?:realizara|efectuara|hara)")
PAGO_FUERTE = re.compile(
    r"mensual|bimestral|trimestral|semestral|periodicidad|transferencia|certificaci|\bhitos?\b|"
    r"\b(?:30|treinta|sesenta|60)\s*dias|plazo (?:de|para el) (?:pago|abono)|abonos? a cuenta|"
    r"pagos? parciales|a la finalizacion|unico pago|pago unico|conformidad")
PAGO_DIRECCION = re.compile(
    r"direccion|domicilio|avenida|\bavda\b|\bcalle\b|\bc/|\bplaza\b|\bpaseo\b|codigo postal|"
    r"\bc\.?p\.?\s*\d|\b\d{5}\b|oficina contable|organo gestor|unidad tramitadora|\bdir ?3\b|"
    r"\bface\b|codigos? dir|\b[ael]\d{8}\b|\bnif\b|\bcif\b")


def es_condicion_pago(s: str) -> bool:
    """True si la frase describe condiciones reales de pago (no solo dónde facturar)."""
    f = fold(s)
    if not PAGO_COND.search(f) or is_heading(s):
        return False
    if PAGO_DIRECCION.search(f):
        return bool(PAGO_FUERTE.search(f)) and len(PAGO_DIRECCION.findall(f)) <= 1
    return True


def extraer_pago(c: Corpus) -> tuple[str, str]:
    label_rx = (r"forma de pago|regimen de pagos?|abono del precio|pago del precio|"
                r"forma de abono|condiciones de pago|el pago se (?:realizara|efectuara)|se abonara")
    for h in c.finditer(label_rx, ("PCAP", "ANUNCIO", "FICHA", "PPT")):
        raw, _ = h.after(600)
        line = raw.split("\n", 1)[0].strip(" :.-|")
        if 8 <= len(line) <= 300 and es_condicion_pago(line):
            return sentence_case(cut(line, 300)), h.part.tipo
        sent = sentence_around(h.part.text, h.m.start(), h.m.end(), 350)
        if es_condicion_pago(sent):
            return sentence_case(cut(sent, 320)), h.part.tipo
        for s in first_sentences(raw, 4):
            if es_condicion_pago(s):
                return sentence_case(cut(s, 320)), h.part.tipo
    return NO_CONSTA, ""


def seccion_criterios(c: Corpus) -> Optional[tuple[Part, int, int]]:
    best = None
    rx = (r"criterios? (?:de adjudicacion|de valoracion|que (?:han|habran) de servir de base|"
          r"para la adjudicacion|evaluables)")
    for h in c.finditer(rx, ("PCAP", "ANUNCIO", "FICHA")):
        s = h.m.start()
        seg = h.part.folded[s: s + 7000]
        score = len(re.findall(r"puntos|ptos", seg))
        if best is None or score > best[0]:
            best = (score, h.part, s)
    if best and best[0] > 0:
        _, p, s = best
        return p, s, min(len(p.text), s + 7000)
    return None


PRECIO_RX = re.compile(r"precio|economic|oferta (?:mas )?baja|importe ofertado|oferta economica")

FORMULA_EXCL = re.compile(
    r"\bdeuc\b|documento europeo unico|formulario|solvencia|documentacion administrativa|"
    r"declaracion responsable|\.pdf\b|\bsobre (?:a|1|uno)\b|garantia|clasificacion (?:empresarial|del contratista)|"
    r"habilitacion|https?:|www\.|registro oficial de licitadores|\brolece\b")
FORMULA_SENAL = re.compile(
    r"proporcional|regla de tres|\bformula\b|ponderacion|puntuacion|\bpuntos?\b|"
    r"oferta mas (?:baja|economica|ventajosa)|baja (?:maxima|media)|porcentaje de baja|"
    r"\bp_?\w{0,6}\s*=|\bpmax|\bomin|\bomax")
MATH_RE = re.compile(r"[×x*/÷()+\-]|\d")


def _formula_valida(texto: str) -> bool:
    f = fold(texto)
    return not FORMULA_EXCL.search(f)


def extraer_formula(c: Corpus, sec) -> tuple[str, str]:
    """Fórmula o regla de reparto de puntos del criterio precio (no DEUC/solvencia)."""
    zonas: list[tuple[Part, int, int]] = []
    if sec:
        zonas.append(sec)
    for p in c.iter(("PCAP", "ANUNCIO", "FICHA")):
        zonas.append((p, 0, len(p.text)))

    for p, s, e in zonas:
        lines = p.text[s:e].split("\n")
        for i, line in enumerate(lines):
            if "=" not in line or len(line) > 300 or not _formula_valida(line):
                continue
            izq, der = line.split("=", 1)
            if not re.search(r"[A-Za-z]", izq) or len(izq.strip()) > 40:
                continue
            if not MATH_RE.search(der) or not re.search(r"[A-Za-z]", der):
                continue
            ctx = fold(" ".join(lines[max(0, i - 4): i + 4]))
            if not PRECIO_RX.search(ctx) or not FORMULA_SENAL.search(ctx):
                continue
            if FORMULA_EXCL.search(fold(" ".join(lines[max(0, i - 2): i + 2]))):
                continue
            acc = [line.strip()]
            for nxt in lines[i + 1: i + 6]:
                nf = fold(nxt.strip())
                if (re.match(r"(?:donde|siendo|en la que|en el que|[a-z]{1,6}\s*[:=]|-|•)", nf)
                        and len(nxt) < 250 and _formula_valida(nxt)):
                    acc.append(nxt.strip())
                elif len(acc) > 1:
                    break
            return cut(" ".join(acc), 480), p.tipo

    regla_rx = (r"proporcional|regla de tres|\bformula\b|inversamente|"
                r"(?:maxima|mayor) puntuacion|se (?:otorgara|asignara|atribuira)n? (?:la )?(?:maxima|\d+ puntos)")
    for p, s, e in zonas:
        seg_f = p.folded[s:e]
        for m in re.finditer(regla_rx, seg_f):
            sent = sentence_around(p.text, m.start() + s, m.end() + s, 350)
            sf = fold(sent)
            if (PRECIO_RX.search(sf) and FORMULA_SENAL.search(sf) and _formula_valida(sent)
                    and not is_heading(sent)):
                return cut(sent, 420), p.tipo

    for h in c.finditer(r"unico criterio|criterio unico|(?:atendiendo|en base) (?:exclusivamente |unicamente )?al precio|"
                        r"precio mas bajo", ("PCAP", "ANUNCIO", "FICHA")):
        return ("Adjudicación a la oferta de menor precio (deducido: el precio es el único criterio, "
                "no se aplica fórmula de reparto de puntos)"), h.part.tipo
    return NO_CONSTA, ""


def como_se_calcula(c: Corpus, sec, criterio: str, tipo: str, formula: str) -> str:
    prefijo = {"OBJ": "Automático. ", "SUBJ": "Juicio de valor. "}.get(tipo.upper(), "")
    cf = fold(criterio)
    if PRECIO_RX.search(cf) and formula != NO_CONSTA:
        return prefijo + "Según la fórmula del precio (ver abajo)."
    if not sec:
        return (prefijo + NO_CONSTA).strip()
    p, s, e = sec
    stop = {"criterio", "criterios", "oferta", "ofertas", "valoracion", "propuesta", "lote", "puntos"}
    words = [w for w in re.findall(r"[a-z]{4,}", cf) if w not in stop][:3]
    if not words:
        return (prefijo + NO_CONSTA).strip()
    rx = r"\b" + r"\W+(?:\w+\W+){0,3}?".join(map(re.escape, words))
    m = re.search(rx, p.folded[s:e])
    if not m:
        return (prefijo + NO_CONSTA).strip()
    after = p.text[s + m.end(): s + m.end() + 450]
    after = re.sub(r"^[^A-Za-zÁÉÍÓÚÑáéíóúñ]{0,40}?(?:hasta\s+)?\d{1,3}(?:[.,]\d+)?\s*(?:puntos|ptos?\.?)\W*", "", after)
    sents = first_sentences(after, 2)
    if not sents:
        return (prefijo + NO_CONSTA).strip()
    return prefijo + cut(" ".join(sents), 260)


ROW_RE = re.compile(
    r"^[ \t|]*(?:[a-z0-9]{1,3}[.)\-]{1,2}\s*)?([a-z(][^\n|]{2,110}?)[\s.:\-–|…_]*\(?\s*"
    r"(?:hasta\s+(?:un\s+)?(?:maximo\s+de\s+|max\.?\s*)?)?(\d{1,3}(?:[.,]\d{1,2})?)\s*"
    r"(?:puntos|ptos?\b\.?|pts?\b\.?)", re.M)
ROW_EXCLUDE = re.compile(r"\b(?:obtendra|obtendran|otorgara|otorgaran|asignara|asignaran|recibira|"
                         r"recibiran|corresponden?|se valorara|total|umbral|minimo|maxima puntuacion|"
                         r"puntuacion maxima|se le asignaran)\b")


def extraer_baremo(c: Corpus, feed: FeedInfo, formula: str) -> tuple[list[dict], str, list[str]]:
    avisos: list[str] = []
    sec = seccion_criterios(c)
    filas: list[dict] = []
    fuente = ""
    if feed.criterios:
        fuente = "metadatos"
        for cr in feed.criterios:
            peso = cr.get("peso")
            puntos = fmt_num(float(peso)) if peso and re.fullmatch(r"[\d.]+", peso) else NO_CONSTA
            filas.append({"criterio": cr["criterio"], "puntos": puntos,
                          "como": como_se_calcula(c, sec, cr["criterio"], cr.get("tipo", ""), formula)})
    elif sec:
        p, s, e = sec
        fuente = p.tipo
        seg_f = p.folded[s:e]
        found = list(ROW_RE.finditer(seg_f))
        seen: set[str] = set()
        for i, m in enumerate(found):
            label_f = m.group(1).strip(" .:-")
            if ROW_EXCLUDE.search(label_f) or len(label_f) < 3:
                continue
            key = re.sub(r"\W+", " ", label_f).strip()
            if key in seen:
                continue
            pts = float(m.group(2).replace(",", "."))
            if pts <= 0 or pts > 100:
                continue
            seen.add(key)
            label = one_line(p.text[s + m.start(1): s + m.end(1)]).strip(" .:-")
            nxt = found[i + 1].start() if i + 1 < len(found) else m.end() + 300
            how_raw = p.text[s + m.end(): s + min(nxt, m.end() + 400)]
            how = cut(" ".join(first_sentences(how_raw.lstrip(" .:-|)"), 2, 8)), 240)
            if PRECIO_RX.search(label_f) and formula != NO_CONSTA:
                how = "Según la fórmula del precio (ver abajo)."
            filas.append({"criterio": cut(label, 120), "puntos": fmt_num(pts),
                          "como": how if len(how) > 10 else NO_CONSTA})
            if len(filas) >= 12:
                break
    if not filas:
        for h in c.finditer(r"unico criterio|criterio unico|precio mas bajo|"
                            r"(?:atendiendo|en base) (?:exclusivamente |unicamente )?al precio",
                            ("PCAP", "ANUNCIO", "FICHA")):
            filas.append({"criterio": "Precio",
                          "puntos": "100 (deducido: único criterio de adjudicación)",
                          "como": "Se adjudica a la oferta de menor precio."})
            fuente = h.part.tipo
            break
    nums = []
    for f in filas:
        try:
            nums.append(float(str(f["puntos"]).split(" ")[0].replace(",", ".")))
        except ValueError:
            pass
    if nums and len(nums) == len(filas):
        total = sum(nums)
        if abs(total - 100) > 0.01 and not any("Lote" in f["criterio"] for f in filas):
            avisos.append(f"la suma de puntos del baremo es {fmt_num(total)} (no 100): revisar")
    return filas, fuente, avisos


def extraer_anormalidad(c: Corpus) -> tuple[str, str]:
    rx = r"anormalmente baj|anormales? o desproporcionad|desproporcionad|temerari|valores anormales"
    fallback = ("", "")
    for h in c.finditer(rx, ("PCAP", "ANUNCIO", "FICHA", "PPT")):
        p = h.part
        seg = p.text[max(0, h.m.start() - 250): h.m.end() + 1000]
        segf = fold(seg)
        sents = sentences(seg)
        sents = [s for s in sents if not is_heading(s)]
        picked = [s for s in sents if re.search(
            r"%|por ciento|unidades porcentuales|articulo 85|art\. ?85|media aritmetica|"
            r"inferior en mas de|baja superior", fold(s))]
        prefijo = ""
        if re.search(r"(?:articulo|art\.?) ?85", segf) and re.search(
                r"rglcap|reglamento general de la ley|1098/2001", segf):
            prefijo = "Art. 85 RGLCAP. "
        if picked:
            texto = cut(" ".join(picked[:2]), 450)
            if prefijo and re.search(r"(?:articulo|art\.?) ?85", fold(texto)):
                prefijo = ""
            return prefijo + texto, p.tipo
        if prefijo:
            return prefijo.strip(), p.tipo
        if not fallback[0]:
            fallback = (cut(sentence_around(p.text, h.m.start(), h.m.end(), 350), 380), p.tipo)
    if fallback[0]:
        return f"«{fallback[0]}» (sin parámetros numéricos en el pliego)", fallback[1]
    return NO_CONSTA, ""


def extraer_cierre(feed: FeedInfo, c: Corpus, pub: Optional[date]) -> tuple[str, str]:
    if feed.cierre_fecha:
        hora = f"a las {feed.cierre_hora} h" if feed.cierre_hora else f"(hora: {NO_CONSTA})"
        return f"{fmt_date(feed.cierre_fecha)} {hora}", "metadatos"
    rx = (r"fin(?:al)? (?:del )?plazo de presentacion|fecha (?:limite|fin|final|de fin) "
          r"(?:de )?(?:presentacion|recepcion)|plazo de presentacion(?: de (?:ofertas|proposiciones))?|"
          r"presentacion de (?:ofertas|proposiciones)|fecha limite")
    relativo = None
    for h in c.finditer(rx, ("FICHA", "ANUNCIO", "PCAP")):
        _, seg = h.after(260)
        for d, ds, de in find_dates(seg):
            if pub and not (pub <= d <= pub + timedelta(days=180)):
                continue
            hora = find_time(seg[de: de + 60]) or find_time(seg[max(0, ds - 45): ds])
            txt_h = f"a las {hora} h" if hora else f"(hora: {NO_CONSTA})"
            return f"{fmt_date(d)} {txt_h}", h.part.tipo
        rm = re.search(rf"\b({NUMW}|\d{{1,3}})\s*(?:\(\s*\d+\s*\)\s*)?dias\s*(naturales|habiles)?", seg)
        if rm and relativo is None and re.search(r"publicacion|anuncio|siguiente", seg[rm.end(): rm.end() + 120]):
            relativo = (to_int(rm.group(1)), rm.group(2), find_time(seg), h.part.tipo)
    if relativo and relativo[0] and pub:
        n, clase, hora, tipo = relativo
        if clase == "habiles":
            return (f"{NO_CONSTA} (el pliego fija {fmt_dur(n, 'dh')} desde la publicación del "
                    f"{fmt_date(pub)}; la fecha exacta depende del calendario de festivos)"), tipo
        fin = pub + timedelta(days=n)
        nota = fmt_dur(n, "dn") if clase else f"{fmt_dur(n, 'd')} (naturales por defecto, DA 12.ª LCSP)"
        txt_h = f"a las {hora} h" if hora else f"(hora: {NO_CONSTA})"
        return (f"{fmt_date(fin)} {txt_h} (deducido: publicación {fmt_date(pub)} + {nota}; "
                f"si vence en día inhábil se traslada al siguiente hábil)"), tipo
    return NO_CONSTA, ""


PLATAFORMAS = [
    (r"herramienta de preparacion y presentacion de ofertas",
     "Herramienta de preparación y presentación de ofertas de la PLACSP"),
    (r"plataforma de contratacion del sector publico|contrataciondelestado\.es|\bplacsp\b",
     "Plataforma de Contratación del Sector Público (contrataciondelestado.es)"),
    (r"sobre digital|contractaciopublica|contractacio publica", "Sobre Digital / Plataforma de Contractació Pública (Catalunya)"),
    (r"contratacion\.?canarias|plataforma de contratacion de canarias", "Plataforma de Contratación de Canarias"),
    (r"kontratazio|contratacion\.euskadi|euskadi\.eus", "Plataforma de Contratación Pública en Euskadi"),
    (r"contratos-publicos\.comunidad\.madrid|comunidad de madrid", "Portal de Contratación de la Comunidad de Madrid"),
    (r"contratosdegalicia|plataforma de contratos publicos de galicia", "Plataforma de Contratos Públicos de Galicia"),
    (r"junta de andalucia|\bsirec\b", "Sistema de licitación electrónica de la Junta de Andalucía"),
    (r"\bvortal\b", "Vortal"), (r"\bplyca\b", "PLYCA"), (r"licit@|\blicitae\b", "Licit@"),
    (r"sede electronica", "Sede electrónica del órgano de contratación"),
    (r"registro (?:general|electronico)", "Registro del órgano de contratación"),
]


def extraer_presentacion(feed: FeedInfo, c: Corpus) -> tuple[str, str]:
    rx = (r"lugar de presentacion|presentacion de (?:las )?(?:ofertas|proposiciones)|"
          r"(?:se|seran|deberan) presentar(?:se|an)?|presentaran (?:sus |las )?(?:ofertas|proposiciones)|"
          r"medios electronicos|licitacion electronica")
    found: list[str] = []
    tipo = ""
    for h in c.finditer(rx, ("FICHA", "ANUNCIO", "PCAP")):
        seg = h.part.folded[max(0, h.m.start() - 80): h.m.end() + 350]
        for prx, label in PLATAFORMAS:
            if re.search(prx, seg) and label not in found:
                found.append(label)
                tipo = tipo or h.part.tipo
        if found:
            break
    if "Herramienta de preparación y presentación de ofertas de la PLACSP" in found:
        found = [f for f in found if not f.startswith("Plataforma de Contratación del Sector")]
    if found:
        modo = feed.presentacion or "Electrónica"
        return f"{modo}: {'; '.join(found[:2])}", tipo or "pliego"
    if feed.presentacion:
        return f"{feed.presentacion} (según el anuncio; plataforma concreta: {NO_CONSTA.lower()})", "metadatos"
    return NO_CONSTA, ""


# --------------------------------------------------------------------------- #
# Proceso por licitación
# --------------------------------------------------------------------------- #


@dataclass
class Resultado:
    estado: str
    motivos: list[str]
    titulo: str
    expediente: str
    organo: str
    enlace: str
    fecha_publicacion: Optional[str]
    que_piden: str = NO_CONSTA
    importe_sin_iva: str = NO_CONSTA
    importe_con_iva: str = NO_CONSTA
    duracion: str = NO_CONSTA
    prorrogas: str = NO_CONSTA
    forma_pago: str = NO_CONSTA
    baremo: list[dict] = field(default_factory=list)
    formula_precio: str = NO_CONSTA
    anormalidad: str = NO_CONSTA
    cierre_fecha_hora: str = NO_CONSTA
    donde_presenta: str = NO_CONSTA
    fuentes: dict = field(default_factory=dict)
    senales_tematicas: dict = field(default_factory=dict)
    documentos: list[dict] = field(default_factory=list)
    avisos: list[str] = field(default_factory=list)
    carpeta: str = ""
    modo: str = "heuristico"


def procesar(folder: Path, base: Path, meta: dict, args) -> Resultado:
    feed = parse_feed(folder / "entrada_feed.xml")
    corpus, infos = load_documents(folder, base, meta, args.max_paginas_pdf)

    pub = None
    try:
        pub = date.fromisoformat((meta.get("fecha_publicacion") or "")[:10])
    except ValueError:
        pass

    r = Resultado(
        estado=VALIDA, motivos=[],
        titulo=one_line(meta.get("titulo") or "") or NO_CONSTA,
        expediente=meta.get("expediente") or NO_CONSTA,
        organo=meta.get("organo_contratacion") or NO_CONSTA,
        enlace=meta.get("url_ficha") or NO_CONSTA,
        fecha_publicacion=pub.isoformat() if pub else None,
        carpeta=str(folder.relative_to(base)) if folder.is_relative_to(base) else str(folder),
        documentos=[asdict(i) for i in infos],
    )
    r.avisos += [f"{i.nombre}: {i.aviso}" for i in infos if i.aviso and i.tipo != "duplicado"]
    if not corpus.has("PCAP"):
        r.avisos.append("no hay PCAP legible: datos de pliego limitados")
    if not corpus.has("PPT"):
        r.avisos.append("no hay PPT legible")

    # --- Extracción heurística ---
    r.que_piden, f_obj = extraer_objeto(corpus, meta)
    imp = extraer_importes(meta, feed, corpus)
    r.importe_sin_iva, r.importe_con_iva = imp.sin_iva, imp.con_iva
    r.duracion, dur, f_dur = extraer_duracion(feed, corpus)
    r.prorrogas, f_pro = extraer_prorrogas(feed, corpus, dur)
    r.forma_pago, f_pago = extraer_pago(corpus)
    r.formula_precio, f_form = extraer_formula(corpus, seccion_criterios(corpus))
    r.baremo, f_bar, av_bar = extraer_baremo(corpus, feed, r.formula_precio)
    r.avisos += av_bar
    r.anormalidad, f_anor = extraer_anormalidad(corpus)
    r.cierre_fecha_hora, f_cie = extraer_cierre(feed, corpus, pub)
    r.donde_presenta, f_don = extraer_presentacion(feed, corpus)
    r.fuentes = {"que_piden": f_obj, "importes": imp.fuente, "duracion": f_dur, "prorrogas": f_pro,
                 "forma_pago": f_pago, "baremo": f_bar, "formula_precio": f_form,
                 "anormalidad": f_anor, "cierre": f_cie, "donde_presenta": f_don}

    # --- Filtros ---
    descartes, dudas = [], []
    if pub is None:
        dudas.append("fecha de publicación no disponible")
    elif pub != args.fecha:
        descartes.append(f"publicada el {fmt_date(pub)}, no el {fmt_date(args.fecha)}")

    if imp.sin_valor is not None:
        if imp.sin_valor >= args.max_importe:
            descartes.append(f"importe sin IVA {fmt_eur(imp.sin_valor)} ≥ {fmt_eur(args.max_importe)}")
    elif imp.con_valor is not None and imp.con_valor < args.max_importe:
        pass
    else:
        dudas.append("importe sin IVA no verificable")

    objeto_tema = r.que_piden if r.que_piden != NO_CONSTA and f_obj != "metadatos" else ""
    tema, motivo_tema, senales = clasificar_tema(meta, objeto_tema)
    r.senales_tematicas = senales
    if tema == DESCARTADA:
        descartes.append(motivo_tema)
    elif tema == DUDOSA:
        dudas.append(motivo_tema)

    if descartes:
        r.estado, r.motivos = DESCARTADA, descartes + dudas
    elif dudas:
        r.estado, r.motivos = DUDOSA, dudas
    else:
        r.estado, r.motivos = VALIDA, [motivo_tema]
    return r


# --------------------------------------------------------------------------- #
# Carga de expedientes
# --------------------------------------------------------------------------- #


def cargar_expedientes(base: Path) -> list[tuple[Path, dict]]:
    indice: dict[str, dict] = {}
    for nombre in ("licitaciones.json", "revision_manual_sin_importe.json"):
        p = base / nombre
        if not p.exists():
            continue
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
            for rec in data.get("licitaciones", []):
                if rec.get("carpeta"):
                    indice[Path(rec["carpeta"]).name] = rec
        except (json.JSONDecodeError, OSError) as e:
            LOG.warning("No se pudo leer %s: %s", p, e)

    exp_dir = base / "expedientes"
    if not exp_dir.is_dir():
        raise FileNotFoundError(f"No existe {exp_dir}")
    out = []
    for folder in sorted(p for p in exp_dir.iterdir() if p.is_dir()):
        meta = None
        mp = folder / "metadata.json"
        if mp.exists():
            try:
                meta = json.loads(mp.read_text(encoding="utf-8"))
            except (json.JSONDecodeError, OSError) as e:
                LOG.warning("metadata.json ilegible en %s: %s", folder.name, e)
        if meta is None:
            meta = indice.get(folder.name)
        elif folder.name in indice:
            for k, v in indice[folder.name].items():
                meta.setdefault(k, v)
        if meta is None:
            LOG.warning("Sin metadatos para %s: se omite", folder.name)
            continue
        out.append((folder, meta))
    return out


# --------------------------------------------------------------------------- #
# Salidas
# --------------------------------------------------------------------------- #


def render_bloque(r: Resultado) -> str:
    titulo = r.titulo + (f" {REVISAR}" if r.estado == DUDOSA else "")
    L = [
        f"### {one_line(titulo)}",
        f"- **Número de expediente:** {one_line(r.expediente)}",
        f"- **Órgano de contratación:** {one_line(r.organo)}",
        f"- **Título:** {one_line(r.titulo)}",
        f"- **Enlace directo:** {r.enlace}",
        "",
        "**Qué piden:**",
        one_line(r.que_piden),
        "",
        "**Cuánto pagan:**",
        f"- **Importe sin IVA:** {one_line(r.importe_sin_iva)}",
        f"- **Importe con IVA:** {one_line(r.importe_con_iva)}",
        f"- **Duración:** {one_line(r.duracion)}",
        f"- **Prórrogas:** {one_line(r.prorrogas)}",
        f"- **Forma de pago:** {one_line(r.forma_pago)}",
        "",
        "**Baremo:**",
        "| criterio | puntos | cómo se calcula |",
        "| :--- | :--- | :--- |",
    ]
    filas = r.baremo or [{"criterio": NO_CONSTA, "puntos": NO_CONSTA, "como": NO_CONSTA}]
    for f in filas:
        L.append(f"| {md_cell(f['criterio'])} | {md_cell(f['puntos'])} | {md_cell(f['como'])} |")
    L += [
        f"- **Fórmula del precio:** {one_line(r.formula_precio)}",
        f"- **Criterio de anormalidad / baja temeraria:** {one_line(r.anormalidad)}",
        "",
        "**Cierre:**",
        f"- **Fecha y hora exacta:** {one_line(r.cierre_fecha_hora)}",
        f"- **Dónde se presenta:** {one_line(r.donde_presenta)}",
    ]
    return "\n".join(L)


def escribir_salidas(resultados: list[Resultado], args) -> None:
    validas = [r for r in resultados if r.estado == VALIDA]
    dudosas = [r for r in resultados if r.estado == DUDOSA]
    descartadas = [r for r in resultados if r.estado == DESCARTADA]
    key = lambda r: (fold(r.organo), fold(r.titulo))
    validas.sort(key=key)
    dudosas.sort(key=key)

    md = [
        f"# Licitaciones de desarrollo web, software e IA — publicadas el {fmt_date(args.fecha)}",
        "",
        f"_Importe sin IVA inferior a {fmt_eur(args.max_importe)} · Generado el "
        f"{datetime.now().strftime('%d/%m/%Y %H:%M')} · Válidas: {len(validas)} · "
        f"En duda: {len(dudosas)} · Descartadas: {len(descartadas)}_",
        "",
    ]
    for r in validas + dudosas:
        md += [render_bloque(r), "", "---", ""]
    if not (validas or dudosas):
        md += ["_No hay licitaciones que cumplan los criterios._", ""]
    if descartadas:
        md += ["## Anexo: licitaciones descartadas", "",
               "| expediente | título | motivo |", "| :--- | :--- | :--- |"]
        for r in sorted(descartadas, key=key):
            md.append(f"| {md_cell(r.expediente)} | {md_cell(cut(r.titulo, 90))} | "
                      f"{md_cell('; '.join(r.motivos))} |")
        md.append("")

    args.salida_md.parent.mkdir(parents=True, exist_ok=True)
    args.salida_md.write_text("\n".join(md), encoding="utf-8")
    payload = {
        "generado": datetime.now().isoformat(timespec="seconds"),
        "criterios": {"fecha_publicacion": args.fecha.isoformat(),
                      "importe_maximo_sin_iva_exclusivo": args.max_importe,
                      "modo": "heuristico"},
        "totales": {"validas": len(validas), "dudosas": len(dudosas), "descartadas": len(descartadas)},
        "licitaciones": [asdict(r) for r in validas + dudosas],
        "descartadas": [asdict(r) for r in descartadas],
    }
    args.salida_json.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #


def parse_args(argv=None):
    p = argparse.ArgumentParser(
        description="Informe de 4 bloques a partir de los pliegos descargados.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("--base", type=Path, default=Path("output_2026_11_24"),
                   help="Carpeta generada por licitaciones_ti.py")
    p.add_argument("--fecha", type=date.fromisoformat, default=date(2026, 11, 24),
                   help="Fecha de publicación exacta (AAAA-MM-DD)")
    p.add_argument("--max-importe", type=float, default=70000.0,
                   help="Importe sin IVA máximo (estrictamente inferior)")
    p.add_argument("--salida-md", type=Path, default=None,
                   help="Informe Markdown (por defecto <base>/informe_4_bloques.md)")
    p.add_argument("--salida-json", type=Path, default=None,
                   help="Informe JSON (por defecto <base>/informe_4_bloques.json)")
    p.add_argument("--max-paginas-pdf", type=int, default=150)
    p.add_argument("--limit", type=int, default=0, help="Procesar solo N expedientes (prueba)")
    p.add_argument("-v", "--verbose", action="store_true")
    a = p.parse_args(argv)
    a.salida_md = a.salida_md or a.base / "informe_4_bloques.md"
    a.salida_json = a.salida_json or a.base / "informe_4_bloques.json"
    return a


def setup_logging(base: Path, verbose: bool) -> None:
    fmt = logging.Formatter("%(asctime)s | %(levelname)-7s | %(message)s", "%H:%M:%S")
    LOG.setLevel(logging.DEBUG)
    LOG.handlers.clear()
    ch = logging.StreamHandler(sys.stdout)
    ch.setLevel(logging.DEBUG if verbose else logging.INFO)
    ch.setFormatter(fmt)
    LOG.addHandler(ch)
    if base.is_dir():
        fh = logging.FileHandler(base / "informe.log", encoding="utf-8")
        fh.setLevel(logging.DEBUG)
        fh.setFormatter(fmt)
        LOG.addHandler(fh)


def main(argv=None) -> int:
    args = parse_args(argv)
    setup_logging(args.base, args.verbose)
    if pdfplumber is None and PdfReader is None and not shutil.which("pdftotext"):
        LOG.warning("No hay lector de PDF: instala 'pip install pdfplumber pypdf'")
    try:
        expedientes = cargar_expedientes(args.base)
    except FileNotFoundError as e:
        LOG.error("%s. Ejecuta antes licitaciones_ti.py o indica --base.", e)
        return 2
    if args.limit:
        expedientes = expedientes[: args.limit]
    LOG.info("Expedientes a analizar: %d", len(expedientes))

    resultados: list[Resultado] = []
    exit_code = 0
    try:
        for i, (folder, meta) in enumerate(expedientes, 1):
            LOG.info("[%d/%d] %s", i, len(expedientes), folder.name)
            try:
                r = procesar(folder, args.base, meta, args)
            except Exception as e:
                LOG.exception("  Error procesando %s: %s", folder.name, e)
                r = Resultado(estado=DUDOSA, motivos=[f"error en el análisis: {e}"],
                              titulo=meta.get("titulo") or folder.name,
                              expediente=meta.get("expediente") or NO_CONSTA,
                              organo=meta.get("organo_contratacion") or NO_CONSTA,
                              enlace=meta.get("url_ficha") or NO_CONSTA,
                              fecha_publicacion=meta.get("fecha_publicacion"),
                              carpeta=folder.name)
            LOG.info("  → %s%s", r.estado.upper(),
                     f" ({'; '.join(r.motivos)})" if r.estado != VALIDA else "")
            for a in r.avisos:
                LOG.debug("  aviso: %s", a)
            resultados.append(r)
    except KeyboardInterrupt:
        LOG.warning("Interrumpido: se guarda lo procesado hasta ahora")
        exit_code = 130
    finally:
        escribir_salidas(resultados, args)
        n = Counter(r.estado for r in resultados)
        LOG.info("Válidas: %d · En duda: %d · Descartadas: %d",
                 n[VALIDA], n[DUDOSA], n[DESCARTADA])
        LOG.info("Informe: %s", args.salida_md.resolve())
        LOG.info("JSON:    %s", args.salida_json.resolve())
    return exit_code


if __name__ == "__main__":
    sys.exit(main())