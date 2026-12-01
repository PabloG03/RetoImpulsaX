#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
licitaciones_ti.py
==================

Extrae licitaciones públicas españolas publicadas en una fecha concreta
(por defecto 24/11/2026), con importe inferior a un umbral (por defecto
70.000 €) y relacionadas con desarrollo web, software o inteligencia
artificial.

Fuente de datos
---------------
Usa los datos abiertos oficiales de la Plataforma de Contratación del Sector
Público (PLACSP), que se publican como feeds ATOM con formato CODICE:

  * perfiles  -> Licitaciones de perfiles de contratante alojados en PLACSP
  * agregadas -> Licitaciones de plataformas autonómicas agregadas
  * menores   -> Contratos menores

Es más fiable que hacer scraping del buscador web (que es una aplicación JSF
con estado de sesión) y contiene expediente, órgano, importes, CPV, fechas de
anuncio y los enlaces a los pliegos (PCAP / PPT).

Modos de lectura
----------------
  1. Feed en vivo (por defecto): recorre las páginas ATOM hacia atrás desde la
     más reciente hasta pasar la fecha objetivo.
  2. --zip: procesa ficheros ZIP mensuales de datos abiertos ya descargados
     (o una URL a ellos), útil cuando el mes ya está cerrado.

Uso
---
  python licitaciones_ti.py --limit 5            # prueba rápida
  python licitaciones_ti.py                       # ejecución completa
  python licitaciones_ti.py --date 2026-11-24 --max-amount 70000 \\
         --feeds perfiles,agregadas,menores --output output_2026_11_24

Requisitos: Python 3.9+, `pip install requests`
(En Windows, además: `pip install tzdata`)
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import logging
import mimetypes
import random
import re
import sys
import time
import unicodedata
import xml.etree.ElementTree as ET
import zipfile
from dataclasses import asdict, dataclass, field
from datetime import date, datetime, timedelta, timezone
from datetime import time as dtime
from html.parser import HTMLParser
from pathlib import Path
from typing import Callable, Iterator, Optional
from urllib.parse import unquote, urljoin

try:
    import requests
except ImportError:  # pragma: no cover
    sys.exit("Falta la librería 'requests'. Instálala con: pip install requests")

try:
    from zoneinfo import ZoneInfo

    MADRID = ZoneInfo("Europe/Madrid")
except Exception:  # Windows sin tzdata: noviembre es CET (UTC+1)
    MADRID = timezone(timedelta(hours=1), "CET")

LOG = logging.getLogger("licitaciones")

# --------------------------------------------------------------------------- #
# Configuración
# --------------------------------------------------------------------------- #

FEEDS = {
    "perfiles": "https://contrataciondelestado.es/sindicacion/sindicacion_643/"
    "licitacionesPerfilesContratanteCompleto3.atom",
    "agregadas": "https://contrataciondelestado.es/sindicacion/sindicacion_1044/"
    "PlataformasAgregadasSinMenores.atom",
    "menores": "https://contrataciondelestado.es/sindicacion/sindicacion_1143/"
    "contratosMenoresPerfilesContratantes.atom",
}

USER_AGENT = (
    "Mozilla/5.0 (compatible; LicitacionesTI/1.0; "
    "+uso de datos abiertos de contrataciondelestado.es)"
)

# Palabras clave por peso: 3 = muy específicas, 2 = probables, 1 = amplias.
# Se comparan sin tildes y sin distinguir mayúsculas (salvo "IA").
KEYWORD_GROUPS: dict[int, list[str]] = {
    3: [
        "desarrollo web", "desarrollo de software", "desarrollo de aplicaciones",
        "desarrollo informatico", "software", "aplicacion web", "aplicacion movil",
        "aplicaciones moviles", "app movil", "pagina web", "sitio web", "portal web",
        "sede electronica", "inteligencia artificial", "IA generativa",
        "machine learning", "aprendizaje automatico", "deep learning",
        "aprendizaje profundo", "red neuronal", "redes neuronales",
        "procesamiento del lenguaje natural", "vision artificial", "chatbot",
        "asistente virtual", "modelo de lenguaje", "LLM", "big data",
        "ciencia de datos", "data science", "analitica de datos",
        "business intelligence", "saas", "cms", "wordpress", "drupal",
        "microservicios", "mantenimiento evolutivo", "transformacion digital",
    ],
    2: [
        "web", "app", "plataforma digital", "plataforma tecnologica",
        "plataforma web", "sistema de informacion", "sistemas de informacion",
        "informatico", "informatica", "digitalizacion", "base de datos",
        "intranet", "nube", "cloud", "algoritmo", "automatizacion", "IA",
        "programacion", "api", "erp", "crm", "cuadro de mando",
    ],
    1: [
        "aplicacion", "portal", "plataforma", "datos", "digital", "tecnologico",
        "licencias",
    ],
}

# CPV relevantes (prefijos): 72 = servicios TI, 48 = paquetes de software.
DEFAULT_CPV_PREFIXES = ("72", "48")

RETRY_STATUS = {408, 425, 429, 500, 502, 503, 504}

# --------------------------------------------------------------------------- #
# Utilidades generales
# --------------------------------------------------------------------------- #


def norm(text: str) -> str:
    """Minúsculas y sin tildes, para comparar palabras clave."""
    text = unicodedata.normalize("NFKD", text or "")
    return "".join(c for c in text if not unicodedata.combining(c)).lower()


def safe_name(text: str, maxlen: int = 80) -> str:
    """Nombre seguro para ficheros/carpetas (ASCII, sin barras)."""
    text = unicodedata.normalize("NFKD", text or "")
    text = text.encode("ascii", "ignore").decode("ascii")
    text = re.sub(r"[^A-Za-z0-9._-]+", "_", text).strip("._")
    return text[:maxlen] or "sin_nombre"


def parse_dt(value: Optional[str]) -> Optional[datetime]:
    if not value:
        return None
    try:
        dt = datetime.fromisoformat(value.strip().replace("Z", "+00:00"))
    except ValueError:
        LOG.debug("Fecha/hora no parseable: %r", value)
        return None
    return dt if dt.tzinfo else dt.replace(tzinfo=MADRID)


def parse_date(value: Optional[str]) -> Optional[date]:
    if not value:
        return None
    try:
        return date.fromisoformat(value.strip()[:10])
    except ValueError:
        LOG.debug("Fecha no parseable: %r", value)
        return None


def parse_amount(value: Optional[str]) -> Optional[float]:
    if not value:
        return None
    try:
        return float(value.strip().replace(",", "."))
    except ValueError:
        return None


# --------------------------------------------------------------------------- #
# Ayudantes XML independientes del prefijo de namespace
# (CODICE usa varios namespaces y versiones; buscamos por nombre local)
# --------------------------------------------------------------------------- #


def lname(tag) -> str:
    return tag.rsplit("}", 1)[-1] if isinstance(tag, str) else ""


def child(el: Optional[ET.Element], name: str) -> Optional[ET.Element]:
    if el is None:
        return None
    for c in el:
        if lname(c.tag) == name:
            return c
    return None


def children(el: Optional[ET.Element], name: str) -> list[ET.Element]:
    return [] if el is None else [c for c in el if lname(c.tag) == name]


def path(el: Optional[ET.Element], *names: str) -> Optional[ET.Element]:
    for n in names:
        el = child(el, n)
        if el is None:
            return None
    return el


def text(el: Optional[ET.Element], *names: str) -> Optional[str]:
    node = path(el, *names) if names else el
    if node is None or node.text is None:
        return None
    return node.text.strip() or None


# --------------------------------------------------------------------------- #
# Cliente HTTP con reintentos, backoff y pausa entre peticiones
# --------------------------------------------------------------------------- #


class DownloadError(Exception):
    pass


class _Retryable(Exception):
    def __init__(self, msg: str, retry_after: Optional[float] = None):
        super().__init__(msg)
        self.retry_after = retry_after


class HttpClient:
    def __init__(self, timeout: float, retries: int, backoff: float, delay: float):
        self.timeout = timeout
        self.retries = max(1, retries)
        self.backoff = backoff
        self.delay = delay
        self._last = 0.0
        self.session = requests.Session()
        self.session.headers.update(
            {"User-Agent": USER_AGENT, "Accept-Language": "es-ES,es;q=0.9"}
        )

    def _throttle(self) -> None:
        wait = self.delay - (time.monotonic() - self._last)
        if wait > 0:
            time.sleep(wait)
        self._last = time.monotonic()

    def _with_retries(self, desc: str, fn: Callable[[], object]):
        last_err: Optional[Exception] = None
        for attempt in range(1, self.retries + 1):
            self._throttle()
            try:
                return fn()
            except requests.HTTPError as e:  # 4xx no recuperable
                raise DownloadError(f"{desc}: HTTP {e.response.status_code}") from e
            except (
                _Retryable,
                requests.ConnectionError,
                requests.Timeout,
                requests.exceptions.ChunkedEncodingError,
            ) as e:
                last_err = e
                if attempt == self.retries:
                    break
                wait = getattr(e, "retry_after", None) or (
                    self.backoff * 2 ** (attempt - 1) + random.uniform(0, 1)
                )
                LOG.warning(
                    "Intento %d/%d fallido (%s): %s. Reintento en %.1fs",
                    attempt, self.retries, desc, e, wait,
                )
                time.sleep(wait)
        raise DownloadError(f"{desc}: agotados {self.retries} intentos ({last_err})")

    def _get(self, url: str, stream: bool = False) -> requests.Response:
        r = self.session.get(url, timeout=self.timeout, stream=stream)
        if r.status_code in RETRY_STATUS:
            ra = r.headers.get("Retry-After")
            r.close()
            raise _Retryable(
                f"HTTP {r.status_code}",
                float(ra) if ra and ra.isdigit() else None,
            )
        r.raise_for_status()
        return r

    def get_bytes(self, url: str, cache_file: Optional[Path] = None) -> bytes:
        if cache_file and cache_file.exists():
            LOG.debug("Caché: %s", cache_file.name)
            return cache_file.read_bytes()

        def do() -> bytes:
            r = self._get(url)
            return r.content

        data = self._with_retries(f"GET {url}", do)
        if cache_file:
            cache_file.parent.mkdir(parents=True, exist_ok=True)
            cache_file.write_bytes(data)
        return data

    def download(
        self, url: str, dest_dir: Path, base_name: str, max_bytes: int
    ) -> Path:
        """Descarga en streaming; devuelve la ruta final. Reutiliza si ya existe."""
        dest_dir.mkdir(parents=True, exist_ok=True)
        existing = list(dest_dir.glob(f"{base_name}*"))
        existing = [p for p in existing if not p.name.endswith(".part")]
        if existing:
            LOG.debug("Ya descargado: %s", existing[0].name)
            return existing[0]

        def do() -> Path:
            with self._get(url, stream=True) as r:
                fname = filename_from_response(r, base_name)
                target = dest_dir / fname
                tmp = target.with_name(target.name + ".part")
                size = 0
                with open(tmp, "wb") as fh:
                    for chunk in r.iter_content(64 * 1024):
                        size += len(chunk)
                        if size > max_bytes:
                            fh.close()
                            tmp.unlink(missing_ok=True)
                            raise DownloadError(
                                f"supera el límite de {max_bytes // 2**20} MB"
                            )
                        fh.write(chunk)
                tmp.replace(target)
                return target

        return self._with_retries(f"descarga {url}", do)


def filename_from_response(r: requests.Response, base_name: str) -> str:
    """Nombre final: base + extensión (de la base, del servidor o del Content-Type)."""
    def has_ext(s: Optional[str]) -> bool:
        return bool(s and re.search(r"\.[A-Za-z0-9]{2,5}$", s))

    if has_ext(base_name):
        return base_name
    cd = r.headers.get("Content-Disposition", "")
    remote = None
    m = re.search(r"filename\*\s*=\s*[^']*''([^;]+)", cd, re.I)
    if m:
        remote = unquote(m.group(1).strip('" '))
    else:
        m = re.search(r'filename\s*=\s*"?([^";]+)"?', cd, re.I)
        if m:
            remote = m.group(1).strip()
    if has_ext(remote):
        return base_name + Path(remote).suffix.lower()
    ctype = r.headers.get("Content-Type", "").split(";")[0].strip()
    ext = mimetypes.guess_extension(ctype) or ".bin"
    return base_name + (".html" if ext == ".htm" else ext)


# --------------------------------------------------------------------------- #
# Modelo de datos
# --------------------------------------------------------------------------- #


@dataclass
class DocRef:
    tipo: str  # PCAP, PPT, ANEXO, ANUNCIO, GENERAL, FICHA_*
    nombre: str
    url: str
    origen: str  # "feed" o "ficha"
    ruta_local: Optional[str] = None
    error: Optional[str] = None


@dataclass
class Tender:
    entry_id: str
    id_interno: str
    feed: str
    expediente: str
    organo: str
    titulo: str
    resumen: str
    descripcion: str
    estado: str
    tipo_contrato: str
    importe_sin_iva: Optional[float]
    importe_con_iva: Optional[float]
    valor_estimado: Optional[float]
    cpvs: list[str]
    fecha_publicacion: Optional[date]
    fecha_fuente: str
    updated: Optional[datetime]
    url_ficha: str
    documentos: list[DocRef] = field(default_factory=list)
    raw_xml: bytes = b""
    # Rellenados al evaluar
    importe_filtrado: Optional[float] = None
    campo_importe: str = ""
    coincidencias: dict = field(default_factory=dict)
    confianza: str = ""
    hora_publicacion_aprox: str = ""
    carpeta: str = ""


CONTRACT_TYPES = {
    "1": "Suministros", "2": "Servicios", "3": "Obras",
    "21": "Gestión de servicios públicos", "22": "Concesión de servicios",
    "31": "Concesión de obras públicas", "32": "Concesión de obras",
    "40": "Colaboración público-privada", "7": "Administrativo especial",
    "8": "Privado", "50": "Patrimonial", "999": "Otros",
}


# --------------------------------------------------------------------------- #
# Parseo de entradas CODICE
# --------------------------------------------------------------------------- #


def _doc_uri(ref: ET.Element) -> Optional[str]:
    return text(ref, "Attachment", "ExternalReference", "URI")


def extract_publication(cfs: ET.Element) -> tuple[Optional[date], str, list[DocRef]]:
    """Fecha de publicación del anuncio de licitación y enlaces a anuncios."""
    notices: list[tuple[str, str, date]] = []
    docs: list[DocRef] = []
    for vni in children(cfs, "ValidNoticeInfo"):
        code = text(vni, "NoticeTypeCode") or ""
        for aps in children(vni, "AdditionalPublicationStatus"):
            media = text(aps, "PublicationMediaName") or ""
            for ref in children(aps, "AdditionalPublicationDocumentReference"):
                d = parse_date(text(ref, "IssueDate"))
                if d:
                    notices.append((code, media, d))
                uri = _doc_uri(ref)
                if uri:
                    docs.append(DocRef("ANUNCIO", f"{code}_{media}", uri, "feed"))

    def earliest(pred) -> Optional[date]:
        ds = [d for c, m, d in notices if pred(c, m)]
        return min(ds) if ds else None

    for pred, label in (
        (lambda c, m: c == "DOC_CN" and "perfil" in m.lower(), "anuncio_licitacion_perfil"),
        (lambda c, m: c == "DOC_CN", "anuncio_licitacion"),
        (lambda c, m: True, "primer_anuncio"),
    ):
        d = earliest(pred)
        if d:
            return d, label, docs
    return None, "", docs


def parse_entry(entry: ET.Element, feed: str) -> Optional[Tender]:
    cfs = child(entry, "ContractFolderStatus")
    if cfs is None:
        return None
    entry_id = text(entry, "id") or ""
    link_el = next((l for l in children(entry, "link") if l.get("href")), None)
    pp = child(cfs, "ProcurementProject")
    budget = child(pp, "BudgetAmount")

    cpvs = [
        c for c in (
            text(rcc, "ItemClassificationCode")
            for rcc in children(pp, "RequiredCommodityClassification")
        ) if c
    ]
    for lot in children(cfs, "ProcurementProjectLot"):
        lpp = child(lot, "ProcurementProject")
        cpvs += [
            c for c in (
                text(rcc, "ItemClassificationCode")
                for rcc in children(lpp, "RequiredCommodityClassification")
            ) if c and c not in cpvs
        ]

    pub_date, pub_src, docs = extract_publication(cfs)

    for tag, tipo in (
        ("LegalDocumentReference", "PCAP"),
        ("TechnicalDocumentReference", "PPT"),
        ("AdditionalDocumentReference", "ANEXO"),
    ):
        for ref in children(cfs, tag):
            uri = _doc_uri(ref)
            if uri:
                docs.append(DocRef(tipo, text(ref, "ID") or tipo, uri, "feed"))
    for gd in children(cfs, "GeneralDocument"):
        ref = child(gd, "GeneralDocumentDocumentReference")
        uri = _doc_uri(ref) if ref is not None else None
        if uri:
            docs.append(DocRef("GENERAL", text(ref, "ID") or "documento", uri, "feed"))

    type_code = text(pp, "TypeCode") or ""
    return Tender(
        entry_id=entry_id,
        id_interno=entry_id.rstrip("/").rsplit("/", 1)[-1] or hashlib.sha1(
            entry_id.encode()).hexdigest()[:12],
        feed=feed,
        expediente=text(cfs, "ContractFolderID") or "",
        organo=text(cfs, "LocatedContractingParty", "Party", "PartyName", "Name") or "",
        titulo=text(pp, "Name") or text(entry, "title") or "",
        resumen=text(entry, "summary") or "",
        descripcion=text(pp, "Description") or "",
        estado=text(cfs, "ContractFolderStatusCode") or "",
        tipo_contrato=CONTRACT_TYPES.get(type_code, type_code),
        importe_sin_iva=parse_amount(text(budget, "TaxExclusiveAmount")),
        importe_con_iva=parse_amount(text(budget, "TotalAmount")),
        valor_estimado=parse_amount(text(budget, "EstimatedOverallContractAmount")),
        cpvs=cpvs,
        fecha_publicacion=pub_date,
        fecha_fuente=pub_src,
        updated=parse_dt(text(entry, "updated")),
        url_ficha=link_el.get("href") if link_el is not None else "",
        documentos=docs,
        raw_xml=ET.tostring(entry, encoding="utf-8"),
    )


# --------------------------------------------------------------------------- #
# Filtro por palabras clave / CPV
# --------------------------------------------------------------------------- #


@dataclass
class Keyword:
    term: str
    weight: int
    pattern: re.Pattern
    case_sensitive: bool


def build_keywords() -> list[Keyword]:
    kws = []
    for weight, terms in KEYWORD_GROUPS.items():
        for term in terms:
            if term == "IA":  # sigla: sensible a mayúsculas para evitar ruido
                kws.append(Keyword(term, weight, re.compile(r"\bI\.?A\b\.?"), True))
                continue
            body = re.escape(norm(term)).replace(r"\ ", r"\s+")
            pat = re.compile(rf"\b{body}(?:s|es)?\b")
            kws.append(Keyword(term, weight, pat, False))
    return kws


def match_keywords(
    t: Tender, keywords: list[Keyword], cpv_prefixes: tuple[str, ...]
) -> tuple[dict, str]:
    fields = {"titulo": t.titulo, "descripcion": t.descripcion, "resumen": t.resumen}
    normed = {k: norm(v) for k, v in fields.items()}
    hits: dict[str, dict] = {}
    for kw in keywords:
        src = fields if kw.case_sensitive else normed
        where = [k for k, v in src.items() if v and kw.pattern.search(v)]
        if where:
            hits[kw.term] = {"peso": kw.weight, "campos": where}
    cpv_hits = [c for c in t.cpvs if c.startswith(cpv_prefixes)]
    for c in cpv_hits:
        hits[f"CPV:{c}"] = {"peso": 3, "campos": ["cpv"]}

    if not hits:
        return {}, ""
    weights = [h["peso"] for h in hits.values()]
    if max(weights) >= 3:
        conf = "alta"
    elif max(weights) == 2 or sum(weights) >= 3:
        conf = "media"
    else:
        conf = "baja"
    return hits, conf


# --------------------------------------------------------------------------- #
# Lectura de feeds
# --------------------------------------------------------------------------- #


def iter_live_pages(
    client: HttpClient, start_url: str, cache_dir: Path, max_pages: int
) -> Iterator[ET.Element]:
    """Recorre el feed ATOM siguiendo rel='next' (de más reciente a más antiguo)."""
    url: Optional[str] = start_url
    seen: set[str] = set()
    n = 0
    while url and url not in seen and n < max_pages:
        seen.add(url)
        n += 1
        # La primera página cambia constantemente: no se cachea.
        cache = None if n == 1 else cache_dir / (
            hashlib.sha1(url.encode()).hexdigest() + ".atom"
        )
        data = client.get_bytes(url, cache)
        try:
            root = ET.fromstring(data)
        except ET.ParseError as e:
            if cache and cache.exists():
                cache.unlink()
            raise DownloadError(f"XML inválido en {url}: {e}") from e
        LOG.info("  Página %d del feed: %s", n, url.rsplit("/", 1)[-1])
        yield root
        nxt = next(
            (l.get("href") for l in children(root, "link") if l.get("rel") == "next"),
            None,
        )
        url = urljoin(url, nxt) if nxt else None
    if n >= max_pages:
        LOG.warning("Alcanzado --max-pages=%d; puede faltar algún resultado", max_pages)


def iter_zip_roots(client: HttpClient, source: str, cache_dir: Path) -> Iterator[ET.Element]:
    """Itera los .atom contenidos en un ZIP de datos abiertos (ruta local o URL)."""
    if source.startswith(("http://", "https://")):
        data = client.get_bytes(source, cache_dir / safe_name(source.rsplit("/", 1)[-1]))
    else:
        data = Path(source).read_bytes()
    with zipfile.ZipFile(io.BytesIO(data)) as zf:
        names = sorted(n for n in zf.namelist() if n.lower().endswith(".atom"))
        LOG.info("ZIP %s: %d ficheros .atom", Path(source).name, len(names))
        for name in names:
            try:
                yield ET.fromstring(zf.read(name))
            except ET.ParseError as e:
                LOG.error("XML inválido en %s/%s: %s", source, name, e)


# --------------------------------------------------------------------------- #
# Ficha HTML: extracción de enlaces a documentos
# --------------------------------------------------------------------------- #


class LinkExtractor(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.links: list[tuple[str, str]] = []
        self._href: Optional[str] = None
        self._buf: list[str] = []

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            self._href = dict(attrs).get("href")
            self._buf = []

    def handle_data(self, data):
        if self._href is not None:
            self._buf.append(data)

    def handle_endtag(self, tag):
        if tag == "a" and self._href:
            self.links.append((self._href, " ".join("".join(self._buf).split())))
            self._href = None


DOC_URL_HINTS = ("getdocumentsbyid", "getdocumentbyidservlet", "docaccmpnt",
                 ".pdf", ".docx", ".doc", ".zip", ".odt")


def classify_doc(label: str, url: str) -> str:
    s = norm(f"{label} {unquote(url)}")
    if "prescripciones tecnicas" in s or "ppt" in s.split() or "tecnico" in s:
        return "FICHA_PPT"
    if "clausulas administrativas" in s or "pcap" in s or "administrativ" in s:
        return "FICHA_PCAP"
    if "anuncio" in s:
        return "FICHA_ANUNCIO"
    return "FICHA_DOC"


def docs_from_ficha(html: str, base_url: str) -> list[DocRef]:
    parser = LinkExtractor()
    try:
        parser.feed(html)
    except Exception as e:  # HTML malformado: nos quedamos con lo extraído
        LOG.debug("Error parseando HTML: %s", e)
    docs, seen = [], set()
    for href, label in parser.links:
        if not href or href.startswith(("javascript:", "#", "mailto:")):
            continue
        url = urljoin(base_url, href.replace("&amp;", "&"))
        if not any(h in url.lower() for h in DOC_URL_HINTS) or url in seen:
            continue
        seen.add(url)
        docs.append(DocRef(classify_doc(label, url), label or "documento", url, "ficha"))
    return docs


# --------------------------------------------------------------------------- #
# Orquestación
# --------------------------------------------------------------------------- #


class Collector:
    """Acumula la versión más reciente de cada licitación y su primera aparición."""

    def __init__(self, args, keywords: list[Keyword]):
        self.args = args
        self.keywords = keywords
        self.latest: dict[str, Tender] = {}
        self.earliest_updated: dict[str, datetime] = {}
        self.stats = {"entradas": 0, "unicas": 0}

    def add(self, t: Tender) -> None:
        self.stats["entradas"] += 1
        key = t.entry_id or f"{t.feed}:{t.expediente}"
        if t.updated:
            prev = self.earliest_updated.get(key)
            if prev is None or t.updated < prev:
                self.earliest_updated[key] = t.updated
        cur = self.latest.get(key)
        if cur is None or (t.updated and cur.updated and t.updated > cur.updated):
            self.latest[key] = t

    def evaluate(self, t: Tender) -> str:
        """Devuelve 'ok', 'revision' o el motivo de descarte."""
        a = self.args
        key = t.entry_id or f"{t.feed}:{t.expediente}"
        first_seen = self.earliest_updated.get(key)
        if t.fecha_publicacion is None and first_seen:
            t.fecha_publicacion = first_seen.astimezone(MADRID).date()
            t.fecha_fuente = "primera_actualizacion_feed (aprox.)"
        if t.fecha_publicacion != a.date:
            return "fecha"
        if first_seen and first_seen.astimezone(MADRID).date() == a.date:
            t.hora_publicacion_aprox = first_seen.astimezone(MADRID).strftime("%H:%M:%S")

        t.coincidencias, t.confianza = match_keywords(t, self.keywords, a.cpv_prefixes)
        if not t.coincidencias:
            return "palabras_clave"

        order = {
            "sin_iva": ("importe_sin_iva", "valor_estimado", "importe_con_iva"),
            "valor_estimado": ("valor_estimado", "importe_sin_iva", "importe_con_iva"),
            "con_iva": ("importe_con_iva", "importe_sin_iva", "valor_estimado"),
        }[a.amount_field]
        for fname in order:
            val = getattr(t, fname)
            if val is not None:
                t.importe_filtrado, t.campo_importe = val, fname
                break
        if t.importe_filtrado is None:
            return "revision"
        if t.importe_filtrado >= a.max_amount:
            return "importe"
        return "ok"

    def count_confirmed(self) -> int:
        """Coincidencias ya seguras (fecha por anuncio oficial), para --limit."""
        n = 0
        for t in self.latest.values():
            if t.fecha_publicacion == self.args.date and self.evaluate(t) == "ok":
                n += 1
        return n


def collect(args, client: HttpClient, out: Path, keywords) -> Collector:
    col = Collector(args, keywords)
    cache_dir = out / "_cache"
    target_start = datetime.combine(args.date, dtime.min, MADRID)
    stop_before = target_start - timedelta(days=args.margin_days)

    def done_by_limit() -> bool:
        return bool(args.limit) and col.count_confirmed() >= args.limit

    if args.zip:
        for src in args.zip:
            for root in iter_zip_roots(client, src, cache_dir):
                for entry in children(root, "entry"):
                    try:
                        t = parse_entry(entry, Path(src).stem)
                    except Exception as e:
                        LOG.warning("Entrada no parseable: %s", e)
                        continue
                    if t:
                        col.add(t)
                if done_by_limit():
                    LOG.info("Límite alcanzado (--limit %d)", args.limit)
                    return col
        return col

    for feed_name in args.feeds:
        LOG.info("Leyendo feed '%s'", feed_name)
        try:
            for root in iter_live_pages(client, FEEDS[feed_name], cache_dir, args.max_pages):
                newest: Optional[datetime] = None
                for entry in children(root, "entry"):
                    try:
                        t = parse_entry(entry, feed_name)
                    except Exception as e:
                        LOG.warning("Entrada no parseable: %s", e)
                        continue
                    if not t:
                        continue
                    col.add(t)
                    if t.updated and (newest is None or t.updated > newest):
                        newest = t.updated
                if newest and newest < stop_before:
                    LOG.info("  Feed '%s' recorrido hasta %s; fin.", feed_name,
                             newest.astimezone(MADRID).strftime("%d/%m/%Y %H:%M"))
                    break
                if done_by_limit():
                    LOG.info("Límite alcanzado (--limit %d)", args.limit)
                    return col
        except DownloadError as e:
            LOG.error("Feed '%s' interrumpido: %s (se continúa con lo obtenido)", feed_name, e)
    return col


def process_tender(t: Tender, args, client: HttpClient, out: Path) -> None:
    folder = out / "expedientes" / f"{safe_name(t.expediente, 60)}__{safe_name(t.id_interno, 30)}"
    folder.mkdir(parents=True, exist_ok=True)
    t.carpeta = str(folder.relative_to(out))
    (folder / "entrada_feed.xml").write_bytes(t.raw_xml)

    if not args.skip_ficha and t.url_ficha:
        try:
            html_bytes = client.get_bytes(t.url_ficha)
            (folder / "ficha.html").write_bytes(html_bytes)
            html = html_bytes.decode("utf-8", errors="replace")
            known = {d.url for d in t.documentos}
            extra = [d for d in docs_from_ficha(html, t.url_ficha) if d.url not in known]
            t.documentos.extend(extra[: args.max_ficha_docs])
            LOG.debug("  Ficha: %d enlaces adicionales a documentos", len(extra))
        except DownloadError as e:
            LOG.warning("  No se pudo descargar la ficha de %s: %s", t.expediente, e)

    if not args.skip_docs:
        doc_dir = folder / "documentos"
        for i, d in enumerate(t.documentos, 1):
            base = f"{i:02d}_{d.tipo}_{safe_name(Path(d.nombre).stem, 60)}"
            if re.search(r"\.[A-Za-z0-9]{2,5}$", d.nombre):
                base += Path(d.nombre).suffix.lower()
            try:
                p = client.download(d.url, doc_dir, base, args.max_doc_mb * 2**20)
                d.ruta_local = str(p.relative_to(out))
                LOG.info("    ↓ %s", p.name)
            except (DownloadError, OSError) as e:
                d.error = str(e)
                LOG.warning("    ✗ %s (%s): %s", d.tipo, d.nombre, e)

    (folder / "metadata.json").write_text(
        json.dumps(to_record(t, full=True), ensure_ascii=False, indent=2), encoding="utf-8"
    )


def to_record(t: Tender, full: bool = False) -> dict:
    rec = {
        "expediente": t.expediente,
        "organo_contratacion": t.organo,
        "titulo": t.titulo,
        "estado": t.estado,
        "tipo_contrato": t.tipo_contrato,
        "importe_sin_iva": t.importe_sin_iva,
        "importe_con_iva": t.importe_con_iva,
        "valor_estimado": t.valor_estimado,
        "importe_filtrado": t.importe_filtrado,
        "campo_importe_filtrado": t.campo_importe,
        "fecha_publicacion": t.fecha_publicacion.isoformat() if t.fecha_publicacion else None,
        "hora_publicacion_aprox": t.hora_publicacion_aprox,
        "fuente_fecha": t.fecha_fuente,
        "url_ficha": t.url_ficha,
        "terminos_coincidentes": list(t.coincidencias),
        "confianza": t.confianza,
        "cpv": t.cpvs,
        "feed": t.feed,
        "id_interno": t.id_interno,
        "carpeta": t.carpeta,
        "num_documentos": len(t.documentos),
        "documentos_descargados": sum(1 for d in t.documentos if d.ruta_local),
    }
    if full:
        rec["coincidencias_detalle"] = t.coincidencias
        rec["descripcion"] = t.descripcion
        rec["resumen_feed"] = t.resumen
        rec["ultima_actualizacion_feed"] = t.updated.isoformat() if t.updated else None
        rec["documentos"] = [asdict(d) for d in t.documentos]
    return rec


def write_outputs(out: Path, results: list[Tender], review: list[Tender], args, stats) -> None:
    def write_pair(name: str, items: list[Tender]) -> None:
        recs = [to_record(t, full=True) for t in items]
        payload = {
            "generado": datetime.now(MADRID).isoformat(timespec="seconds"),
            "criterios": {
                "fecha_publicacion": args.date.isoformat(),
                "importe_maximo_exclusivo": args.max_amount,
                "campo_importe": args.amount_field,
                "feeds": args.zip or args.feeds,
                "cpv_prefijos": list(args.cpv_prefixes),
            },
            "estadisticas": stats,
            "total": len(recs),
            "licitaciones": recs,
        }
        (out / f"{name}.json").write_text(
            json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8"
        )
        flat = [to_record(t) for t in items]
        cols = list(to_record(items[0]).keys()) if items else list(
            to_record(Tender("", "", "", "", "", "", "", "", "", "", None, None, None,
                             [], None, "", None, "")).keys())
        with open(out / f"{name}.csv", "w", newline="", encoding="utf-8-sig") as fh:
            w = csv.DictWriter(fh, fieldnames=cols, delimiter=";")
            w.writeheader()
            for r in flat:
                r = {k: (" | ".join(map(str, v)) if isinstance(v, list) else v)
                     for k, v in r.items()}
                w.writerow(r)

    write_pair("licitaciones", results)
    write_pair("revision_manual_sin_importe", review)


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #


def parse_args(argv=None):
    p = argparse.ArgumentParser(
        description="Licitaciones TI (web/software/IA) de la PLACSP en una fecha concreta.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    p.add_argument("--date", default="2026-11-24", type=date.fromisoformat,
                   help="Fecha de publicación exacta (AAAA-MM-DD)")
    p.add_argument("--max-amount", type=float, default=70000.0,
                   help="Importe máximo (estrictamente inferior)")
    p.add_argument("--amount-field", choices=("sin_iva", "valor_estimado", "con_iva"),
                   default="sin_iva", help="Importe preferente para el filtro")
    p.add_argument("--feeds", default="perfiles,agregadas,menores",
                   help=f"Feeds a consultar, separados por comas: {','.join(FEEDS)}")
    p.add_argument("--zip", action="append",
                   help="ZIP de datos abiertos (ruta o URL). Repetible. Sustituye a --feeds")
    p.add_argument("--limit", type=int, default=0,
                   help="Modo prueba: procesa como máximo N licitaciones (0 = todas)")
    p.add_argument("--output", type=Path, default=None,
                   help="Carpeta de salida (por defecto output_AAAA_MM_DD)")
    p.add_argument("--max-pages", type=int, default=600,
                   help="Máximo de páginas ATOM a recorrer por feed")
    p.add_argument("--margin-days", type=int, default=1,
                   help="Días extra a recorrer antes de la fecha objetivo")
    p.add_argument("--cpv-prefixes", default=",".join(DEFAULT_CPV_PREFIXES),
                   help="Prefijos CPV que cuentan como coincidencia ('' para desactivar)")
    p.add_argument("--skip-ficha", action="store_true", help="No descargar la ficha HTML")
    p.add_argument("--skip-docs", action="store_true", help="No descargar pliegos/documentos")
    p.add_argument("--max-doc-mb", type=int, default=50, help="Tamaño máximo por documento")
    p.add_argument("--max-ficha-docs", type=int, default=25,
                   help="Máximo de enlaces extra tomados de la ficha HTML")
    p.add_argument("--timeout", type=float, default=30.0)
    p.add_argument("--retries", type=int, default=5)
    p.add_argument("--backoff", type=float, default=2.0, help="Base del backoff exponencial (s)")
    p.add_argument("--delay", type=float, default=0.5, help="Pausa mínima entre peticiones (s)")
    p.add_argument("-v", "--verbose", action="store_true")
    a = p.parse_args(argv)

    a.feeds = [f.strip() for f in a.feeds.split(",") if f.strip()]
    bad = [f for f in a.feeds if f not in FEEDS]
    if bad:
        p.error(f"Feeds desconocidos: {bad}. Opciones: {list(FEEDS)}")
    a.cpv_prefixes = tuple(c.strip() for c in a.cpv_prefixes.split(",") if c.strip())
    if a.output is None:
        a.output = Path(f"output_{a.date:%Y_%m_%d}")
    if a.limit < 0:
        p.error("--limit debe ser >= 0")
    return a


def setup_logging(out: Path, verbose: bool) -> None:
    out.mkdir(parents=True, exist_ok=True)
    fmt = logging.Formatter("%(asctime)s | %(levelname)-7s | %(message)s", "%Y-%m-%d %H:%M:%S")
    LOG.setLevel(logging.DEBUG)
    LOG.handlers.clear()
    ch = logging.StreamHandler(sys.stdout)
    ch.setLevel(logging.DEBUG if verbose else logging.INFO)
    ch.setFormatter(fmt)
    fh = logging.FileHandler(out / "run.log", encoding="utf-8")
    fh.setLevel(logging.DEBUG)
    fh.setFormatter(fmt)
    LOG.addHandler(ch)
    LOG.addHandler(fh)


def main(argv=None) -> int:
    args = parse_args(argv)
    out: Path = args.output
    setup_logging(out, args.verbose)
    LOG.info("Fecha objetivo: %s | importe < %.2f € (%s) | %s",
             args.date.strftime("%d/%m/%Y"), args.max_amount, args.amount_field,
             f"ZIP: {args.zip}" if args.zip else f"feeds: {args.feeds}")
    if args.limit:
        LOG.info("MODO PRUEBA: --limit %d", args.limit)

    client = HttpClient(args.timeout, args.retries, args.backoff, args.delay)
    keywords = build_keywords()
    results: list[Tender] = []
    review: list[Tender] = []
    stats: dict = {}
    exit_code = 0

    try:
        col = collect(args, client, out, keywords)
        motives: dict[str, int] = {}
        for t in col.latest.values():
            r = col.evaluate(t)
            motives[r] = motives.get(r, 0) + 1
            if r == "ok":
                results.append(t)
            elif r == "revision":
                review.append(t)
        stats = {**col.stats, "unicas": len(col.latest), "resultado_evaluacion": motives}
        LOG.info("Entradas leídas: %d | licitaciones únicas: %d | evaluación: %s",
                 col.stats["entradas"], len(col.latest), motives)

        conf_rank = {"alta": 0, "media": 1, "baja": 2}
        results.sort(key=lambda t: (conf_rank.get(t.confianza, 3), t.organo, t.expediente))
        if args.limit:
            results = results[: args.limit]
            review = review[: args.limit]

        LOG.info("Licitaciones que cumplen los criterios: %d (+%d sin importe para revisión)",
                 len(results), len(review))
        for i, t in enumerate(results + review, 1):
            LOG.info("[%d/%d] %s | %s | %s € | %s", i, len(results) + len(review),
                     t.expediente, t.titulo[:70], t.importe_filtrado,
                     ", ".join(list(t.coincidencias)[:4]))
            try:
                process_tender(t, args, client, out)
            except Exception as e:  # un expediente no debe tumbar el resto
                LOG.exception("Error procesando %s: %s", t.expediente, e)
    except KeyboardInterrupt:
        LOG.warning("Interrumpido por el usuario; guardando resultados parciales…")
        exit_code = 130
    except Exception as e:
        LOG.exception("Error inesperado: %s", e)
        exit_code = 1
    finally:
        write_outputs(out, results, review, args, stats)
        LOG.info("Resultados en: %s", out.resolve())
    return exit_code


if __name__ == "__main__":
    sys.exit(main())