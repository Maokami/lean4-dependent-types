#!/usr/bin/env bash
# Textbook verification: automation tests, TypeScript checks, translation checks and, unless
# --automation-only, the Lean workbook starters, rendered site, axiom audit, and license checks.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -m unittest discover -s tests
if [[ -f tests/reader-intake.test.mjs ]]; then
  node --test tests/reader-intake.test.mjs
fi
node ts/build.ts --check
python3 verso/check_translation.py --strict
python3 verso/translation.py
for asset in composer reader study study-math korean-search lean-playground term-popover ui-next; do
  node --check "verso/static/$asset.js"
done
for asset in workbook-drafts workbook-views; do
  node --check "verso/static/$asset.mjs"
done
node --check tests/reader-smoke.js
python3 -IB .github/check_template_drift.py --strict
python3 scripts/check_workflow_locks.py
if [[ "${1:-}" == "--automation-only" ]]; then
  exit 0
fi
python3 verso/workbook.py --check
python3 verso/build_site.py
# Exported definitions and solutions may use only the standard axioms (no sorry).
(cd verso && python3 axiom_audit.py && python3 axiom_audit.py --mutation-test)
python3 verso/check_study.py
python3 verso/check_licenses.py
