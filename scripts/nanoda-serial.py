#!/usr/bin/python3 -I
"""Run Lean 4.36's bundled NanoDa serially on the inherited process stack."""
import json
import os
from pathlib import Path
import sys
import tempfile

binary, lake_config = sys.argv[1:]
config = json.loads(Path(lake_config).read_text())
if config.get("num_threads") != 4:
    raise SystemExit("Unexpected Lake scheduling configuration")
# NanoDa 4c544ed uses a fixed 16 MiB stack for parallel workers.
# Its serial branch checks every declaration on the main thread.
config["num_threads"] = 1
with tempfile.NamedTemporaryFile(mode="w", dir="/tmp") as serial:
    json.dump(config, serial)
    serial.flush()
    # The sandbox's private /tmp is discarded on exit. Preserve checker status.
    os.execv(binary, [binary, serial.name])
