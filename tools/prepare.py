"""Build the prerequisite modules so Lean can open one worksheet directly."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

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


def compile_module(source, folder, env, *, stdout=None):
    subprocess.run(
        ["lean", "--root", str(source.parent), "-o", str(folder / (source.stem + ".olean")),
         str(source)], cwd=ROOT, env=env, stdout=stdout, check=True,
    )


def prepare(unit, folder, checker=None, *, stdout=None):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(folder), env.get("LEAN_PATH")]))
    source_dir = ROOT / "docs/solutions"
    for name in PREREQUISITES.get(unit, []):
        if name == "Checker" and checker is not None:
            # Lean derives the module name from the path under --root.
            with tempfile.TemporaryDirectory() as staging:
                copied = Path(staging) / "Checker.lean"
                copied.write_bytes(checker.read_bytes())
                compile_module(copied, folder, env, stdout=stdout)
        else:
            compile_module(source_dir / (name + ".lean"), folder, env, stdout=stdout)
    return env


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="surrogateescape")
    sys.stderr.reconfigure(encoding="utf-8", errors="surrogateescape")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit", choices=PREREQUISITES)
    parser.add_argument("--checker", type=Path, help="20장이 불러올 19장 제출 파일")
    args = parser.parse_args()
    unit = args.unit
    if args.checker is not None and unit != "Soundness":
        parser.error("--checker는 Soundness와 함께 사용하세요")
    if unit == "Soundness":
        print(f"19장 모듈: {args.checker or '기준 Checker'}", file=sys.stderr)
    folder = ROOT / ".workbook" / unit
    folder.mkdir(parents=True, exist_ok=True)
    try:
        prepare(unit, folder, args.checker, stdout=sys.stderr)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode)
    print(folder)
