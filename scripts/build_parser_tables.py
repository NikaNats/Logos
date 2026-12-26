"""Rebuild src/logos_lang/parser_tables.bin. Run after any change to the grammar:

uv run python scripts/build_parser_tables.py
"""

import io
import zlib

from logos_lang.grammar import PARSER_TABLES, build_parser, parser_tables_key

buffer = io.BytesIO()
build_parser().save(buffer)
PARSER_TABLES.write_bytes(parser_tables_key() + b"\n" + zlib.compress(buffer.getvalue(), 9))
print(f"{PARSER_TABLES}: {PARSER_TABLES.stat().st_size} bytes")
