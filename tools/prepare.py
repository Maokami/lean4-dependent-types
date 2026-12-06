"""Build the prerequisite modules so Lean can open one worksheet directly."""
import argparse
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PREREQUISITES = {
    "Typing": ["Binding"],
    "Transport": ["Binding", "Typing"],
    "Safety": ["Binding", "Typing", "Transport"],
    "Inference": ["Binding", "Typing"],
    "Normalization": ["Binding", "Typing", "Transport", "Safety"],
    "SystemF": ["Binding"],
    "Conversion": ["Products"],
    "Universes": ["Products", "Conversion"],
    "Checker": ["Products", "Conversion", "Universes"],
    "Soundness": ["Products", "Conversion", "Universes", "Checker"],
}


def prepare(unit, folder):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(folder), env.get("LEAN_PATH")]))
    source_dir = ROOT / "docs/solutions"
    for name in PREREQUISITES.get(unit, []):
        subprocess.run(
            ["lean", "--root", str(source_dir), "-o", str(folder / (name + ".olean")),
             str(source_dir / (name + ".lean"))],
            cwd=ROOT, env=env, check=True,
        )
    return env


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit", choices=PREREQUISITES)
    unit = parser.parse_args().unit
    folder = ROOT / ".workbook" / unit
    folder.mkdir(parents=True, exist_ok=True)
    prepare(unit, folder)
    print(folder)
