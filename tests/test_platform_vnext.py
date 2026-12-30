import hashlib
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))

import check_licenses
import review_index
import sheets
import term_popovers
import ui_enhancements


class PlatformVNextTests(unittest.TestCase):
    def test_glossary_index_and_bilingual_term_annotation(self):
        idx = term_popovers.glossary_index()
        terms = idx["terms"]
        self.assertGreaterEqual(len(terms), 45)
        self.assertIn("dependent-product", terms)
        self.assertEqual(
            terms["dependent-product"]["glossary_href_ko"],
            "ko/glossary/index.html#term-dependent-product",
        )
        en_sample = "<main><section><p>Every derivation builds a judgment from an inference rule.</p></section></main>"
        en_out = term_popovers.annotate_page(en_sample, terms, 1, ko=False)
        self.assertIn('class="term-ref term-ref--new" data-term-id="derivation"', en_out)
        self.assertIn('class="term-ref term-ref--new" data-term-id="judgment"', en_out)

        ko_sample = "<main><section><p>모든 유도 트리는 추론 규칙으로 판단을 증명한다.</p></section></main>"
        ko_out = term_popovers.annotate_page(ko_sample, terms, 1, ko=True)
        self.assertIn('data-term-id="inference-rule"', ko_out)
        self.assertIn('data-term-id="judgment"', ko_out)

    def test_reader_notes_four_state_cards_and_chapter_feed(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reviews_dir = root / "reviews"
            reviews_dir.mkdir()
            open_notes_path = root / "open-notes.json"
            discussions_path = root / "discussion-notes.json"
            note_hash = hashlib.sha256(b"q1").hexdigest()

            (reviews_dir / "issues-101.json").write_text(
                json.dumps({
                    "key": "issues-101",
                    "source_url": "https://github.com/Maokami/lean4-dependent-types/issues/101",
                    "target": "chapter-08/#ch08-v2-s2-p-1",
                    "disposition": "change",
                    "contributor": "Ada",
                    "public_question": {
                        "note_hash": note_hash,
                        "title": "Why does synthesis stop before Conv?",
                        "excerpt": "Can synthesis guess the target type?",
                        "pr": 105,
                    },
                    "answer_en": "Synthesis computes one type from the term without guessing a target. Conversion runs only when switching into checking mode.",
                    "answer_ko": "합성은 목표 타입을 추측하지 않고 항에서 타입 하나를 계산합니다. 변환 비교는 검사 모드로 전환할 때만 실행됩니다.",
                }),
                encoding="utf-8",
            )
            open_notes_path.write_text(
                json.dumps({
                    "schema_version": 1,
                    "resolved": {"issues-101": 105},
                    "notes": [{
                        "number": 102,
                        "url": "https://github.com/Maokami/lean4-dependent-types/issues/102",
                        "chapter": 8,
                        "edition": "ko",
                        "anchor": "ch08-v2-s2-p-1",
                        "contributor": None,
                        "title": "연료 소진과 거절의 차이",
                        "excerpt": "outOfFuel과 no는 어떻게 다른가요?",
                        "created_at": "2026-12-29T12:00:00Z",
                    }],
                }),
                encoding="utf-8",
            )
            discussions_path.write_text(
                json.dumps({
                    "schema_version": 1,
                    "repository": "Maokami/lean4-dependent-types",
                    "discussions": [{
                        "number": 55,
                        "url": "https://github.com/Maokami/lean4-dependent-types/discussions/55",
                        "chapter": 8,
                        "edition": "ko",
                        "anchor": "ch08-v2-s2-p-1",
                        "revision": "a" * 40,
                        "title": "양방향 전환 규칙 질문",
                        "excerpt": "검사 모드에서 합성 모드로 언제 넘어가나요?",
                        "contributor": "@reader1",
                        "created_at": "2026-12-28T09:00:00Z",
                        "verifiedAnswer": {
                            "sourceCommentId": 9001,
                            "url": "https://github.com/Maokami/lean4-dependent-types/discussions/55#discussioncomment-9001",
                            "text": "전용 검사 규칙이 없는 항은 Conv를 통해 합성 후 비교합니다.",
                            "contributor": "@Maokami",
                            "created_at": "2026-12-28T10:00:00Z",
                        },
                    }],
                }),
                encoding="utf-8",
            )

            sample_page = (
                '<html><head><base href="../../"></head><body><main>'
                '<section><h1 id="ch08">8</h1><p id="ch08-v2-s2-p-1" data-passage>Rule text.</p></section>'
                '<aside class="study"><div id="chapter-discussion"><!-- approved-reader-questions --></div></aside>'
                '</main></body></html>'
            )
            rendered = review_index.chapter_open_notes(
                sample_page,
                8,
                ko=True,
                notes_path=open_notes_path,
                discussions_path=discussions_path,
                reviews_directory=reviews_dir,
            )
            self.assertIn('data-notes-for="ch08-v2-s2-p-1"', rendered)
            self.assertIn('data-note-count="3"', rendered)
            self.assertIn("완료됨", rendered)
            self.assertIn("검토 중", rendered)
            self.assertIn("답변 완료", rendered)
            self.assertIn("이 장의 공개 질문 3", rendered)

    def test_sheet_workbooks_emit_valid_descriptors_in_both_modes(self):
        for pg_url, expected_editor, expected_proj in (
            ("", "https://live.lean-lang.org/", "lean-v4.36.0"),
            ("https://dt-lean.example.org", "https://dt-lean.example.org/", "DTBook"),
        ):
            with self.subTest(pg_url=pg_url), TemporaryDirectory() as tmp:
                site = Path(tmp)
                with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": pg_url}, clear=False):
                    sheets.write_sheets(site, revision="abcdef1234567890")
                desc_file = site / "workbooks/chapter-08-exercise-ko.json"
                self.assertTrue(desc_file.is_file())
                data = json.loads(desc_file.read_text(encoding="utf-8"))
                self.assertEqual(data["book"], "lean4-dependent-types")
                self.assertEqual(data["edition"], "ko")
                self.assertEqual(data["editor"], expected_editor)
                self.assertEqual(data["project"], expected_proj)
                self.assertEqual(data["fallbackProject"], "lean-v4.36.0")
                self.assertTrue((desc_file.parent / data["starter"]).resolve().is_file())

    def test_ui_enhancements_sets_book_metadata_and_lean_dark_theme(self):
        with TemporaryDirectory() as tmp:
            stage = Path(tmp)
            (stage / "chapter-01").mkdir()
            (stage / "chapter-01/index.html").write_text(
                '<html lang="en"><head><script defer="defer" src="static/reader.js"></script></head>'
                '<body><main><section><h1 id="ch01">Ch 1</h1>'
                '<p id="ch01-v2-s1-p-theorem-1-3" data-passage><strong>Theorem 1.3 (Determinism).</strong> Unique step.</p>'
                '</section></main></body></html>',
                encoding="utf-8",
            )
            (stage / "lean").mkdir()
            (stage / "lean/Ch01.html").write_text(
                '<html lang="en"><head></head><body><pre><span id="step_det">theorem</span></pre></body></html>',
                encoding="utf-8",
            )
            ui_enhancements.enhance_reader(stage)
            ch_html = (stage / "chapter-01/index.html").read_text(encoding="utf-8")
            self.assertIn('data-book-id="lean4-dependent-types"', ch_html)
            self.assertIn('src="static/ui-next.js"', ch_html)
            lean_html = (stage / "lean/Ch01.html").read_text(encoding="utf-8")
            self.assertIn("data-textbook-dark", lean_html)
            xref = json.loads((stage / "static/xref-index.json").read_text(encoding="utf-8"))
            self.assertIn("chapter-01/index.html#ch01-v2-s1-p-theorem-1-3", xref)
            commands = json.loads((stage / "static/command-index.json").read_text(encoding="utf-8"))
            self.assertTrue(any(row["kind"] == "lean" and row["en"] == "step_det" for row in commands))

    def test_workbook_views_resolves_base_relative_descriptors_on_chapter_pages(self):
        script = r"""
import fs from 'node:fs';
import vm from 'node:vm';

const mjsPath = process.argv[1];
let code = fs.readFileSync(mjsPath, 'utf8');
code = code.replace(/^import\s+\{[^}]+\}\s+from\s+["']\.\/workbook-drafts\.mjs["'];/m,
  'const DOCUMENT_LIMIT = 262144; const openDrafts = async () => ({ read: async () => undefined, write: async () => { throw new Error("unused"); }, list: async () => [], history: async () => [] });');
code = code.replaceAll('import.meta.url', JSON.stringify('https://example.org/lean4-dependent-types/static/workbook-views.mjs'));

function runScenario({ locationHref, baseURI, lang, descriptors }) {
  const appended = [];
  const makeEl = (tag) => {
    const children = [];
    const el = {
      tagName: tag.toUpperCase(),
      children,
      parentElement: null,
      dataset: {},
      style: {},
      hidden: false,
      disabled: false,
      textContent: '',
      setAttribute(k, v) { this[k] = v; },
      toggleAttribute() {},
      prepend(...els) {
        for (const c of els) c.parentElement = el;
        children.unshift(...els);
      },
      append(...els) {
        for (const c of els) c.parentElement = el;
        children.push(...els);
      },
      after(...els) {
        const target = el.parentElement ? el.parentElement.children : children;
        for (const c of els) c.parentElement = el.parentElement;
        target.push(...els);
      },
      querySelector(sel) { return sel === '.workbook-launch' ? this._launch : null; },
    };
    return el;
  };
  const roots = descriptors.map((d) => {
    const r = makeEl('div');
    r.dataset.workbookDescriptor = d;
    r._launch = makeEl('div');
    appended.push(r);
    return r;
  });
  const sandbox = {
    URL,
    URLSearchParams,
    TextEncoder,
    Blob,
    Set,
    Array,
    Number,
    Promise,
    Error,
    setTimeout: () => 0,
    clearTimeout: () => {},
    location: new URL(locationHref),
    localStorage: { getItem: () => null, setItem: () => {} },
    matchMedia: () => ({ matches: false, addEventListener() {} }),
    fetch: async () => ({ ok: false }),
    crypto: { randomUUID: () => '00000000-0000-0000-0000-000000000000', subtle: { digest: async () => new ArrayBuffer(32) } },
    window: { addEventListener() {}, removeEventListener() {} },
    document: {
      baseURI,
      title: '',
      documentElement: { lang, dataset: { bookId: 'lean4-dependent-types' }, style: {}, toggleAttribute() {} },
      createElement: makeEl,
      querySelector: () => null,
      querySelectorAll: (sel) => (sel === '[data-workbook-descriptor]' ? roots : []),
    },
  };
  vm.runInNewContext(code, sandbox);
  return roots.map((r) => ({
    launchLabels: r._launch.children.map((c) => c.textContent),
    launchHrefs: r._launch.children.filter((c) => c.href).map((c) => c.href),
    statuses: r.children.filter((c) => c.role === 'status').map((c) => c.textContent),
  }));
}

const en = runScenario({
  locationHref: 'https://example.org/lean4-dependent-types/chapter-01/index.html',
  baseURI: 'https://example.org/lean4-dependent-types/',
  lang: 'en',
  descriptors: [
    'workbooks/chapter-01-exercise-en.json',
    '../outside/chapter-01-exercise-en.json',
    'https://evil.example.org/lean4-dependent-types/workbooks/chapter-01-exercise-en.json',
  ],
});
const ko = runScenario({
  locationHref: 'https://example.org/lean4-dependent-types/ko/chapter-08/index.html',
  baseURI: 'https://example.org/lean4-dependent-types/',
  lang: 'ko',
  descriptors: ['workbooks/chapter-08-exercise-ko.json'],
});
console.log(JSON.stringify({ en, ko }));
"""
        proc = subprocess.run(
            ["node", "--input-type=module", "-e", script, str(ROOT / "verso/static/workbook-views.mjs")],
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertIn("Start practice here", out["en"][0]["launchLabels"])
        self.assertEqual(
            out["en"][0]["launchHrefs"],
            ["https://example.org/lean4-dependent-types/static/workbook.html?exercise=%2Flean4-dependent-types%2Fworkbooks%2Fchapter-01-exercise-en.json"],
        )
        self.assertNotIn("Invalid workbook address.", out["en"][0]["statuses"])
        self.assertEqual(out["en"][1]["statuses"], ["Invalid workbook address."])
        self.assertEqual(out["en"][2]["statuses"], ["Invalid workbook address."])
        self.assertIn("여기서 실습 시작", out["ko"][0]["launchLabels"])
        self.assertNotIn("실습 주소가 올바르지 않습니다.", out["ko"][0]["statuses"])

    def test_workbook_views_handles_numeric_dom_exception_codes_without_throwing(self):
        script = r"""
import fs from 'node:fs';
import vm from 'node:vm';

const mjsPath = process.argv[1];
let code = fs.readFileSync(mjsPath, 'utf8');
code = code.replace(/^import\s+\{[^}]+\}\s+from\s+["']\.\/workbook-drafts\.mjs["'];/m,
  'const DOCUMENT_LIMIT = 524288; const openDrafts = globalThis.__openDrafts;');
code = code.replaceAll('import.meta.url', JSON.stringify('https://example.org/lean4-dependent-types/static/workbook-views.mjs'));

const unhandled = [];
process.on('unhandledRejection', (err) => unhandled.push(String(err)));

const flush = () => new Promise((resolve) => setImmediate(resolve));

async function runWriteFailure(writeError) {
  const listeners = new Map();
  const posted = [];
  const frameWindow = {
    postMessage(msg, origin) { posted.push({ msg, origin }); },
  };
  const makeEl = (tag) => {
    const children = [];
    const el = {
      tagName: tag.toUpperCase(),
      children,
      parentElement: null,
      dataset: {},
      style: {},
      hidden: false,
      disabled: false,
      open: false,
      textContent: '',
      className: '',
      title: '',
      src: '',
      contentWindow: tag === 'iframe' ? frameWindow : null,
      hasChildNodes() { return children.length > 0; },
      replaceChildren(...els) {
        children.length = 0;
        el.append(...els);
      },
      setAttribute(k, v) { this[k] = v; },
      toggleAttribute() {},
      prepend(...els) {
        for (const c of els) c.parentElement = el;
        children.unshift(...els);
      },
      append(...els) {
        for (const c of els) c.parentElement = el;
        children.push(...els);
      },
      after(...els) {
        const target = el.parentElement ? el.parentElement.children : children;
        for (const c of els) c.parentElement = el.parentElement;
        target.push(...els);
      },
      querySelector() { return null; },
    };
    return el;
  };

  const standalone = makeEl('div');
  standalone.dataset.workbookFullscreen = '';

  const descriptorPayload = {
    book: 'lean4-dependent-types',
    edition: 'en',
    chapter: 'chapter-08',
    exercise: 'chapter-08-exercise',
    revision: 'abcdef1234567890',
    starter: '../lean/chapter-08-exercise.lean',
    editor: 'https://dt-lean.example.org/',
    project: 'DTBook',
  };

  const sandbox = {
    URL,
    URLSearchParams,
    TextEncoder,
    Uint8Array,
    Blob,
    Set,
    Array,
    Number,
    String,
    Boolean,
    Promise,
    Error,
    DOMException,
    __openDrafts: async () => ({
      read: async () => undefined,
      write: async () => { throw writeError; },
      list: async () => [],
      history: async () => [],
    }),
    setTimeout: () => 1,
    clearTimeout: () => {},
    location: new URL('https://example.org/lean4-dependent-types/static/workbook.html?exercise=%2Flean4-dependent-types%2Fworkbooks%2Fchapter-08-exercise-en.json'),
    localStorage: { getItem: () => null, setItem: () => {} },
    matchMedia: () => ({ matches: false, addEventListener() {} }),
    fetch: async (url) => {
      const href = String(url);
      if (href.endsWith('.json')) {
        return { ok: true, json: async () => descriptorPayload };
      }
      return { ok: true, text: async () => '-- starter\n' };
    },
    crypto: {
      randomUUID: () => '11111111-2222-3333-4444-555555555555',
      subtle: { digest: async () => new Uint8Array(32).buffer },
    },
    window: {
      addEventListener(type, fn) {
        if (!listeners.has(type)) listeners.set(type, []);
        listeners.get(type).push(fn);
      },
      removeEventListener() {},
    },
    document: {
      baseURI: 'https://example.org/lean4-dependent-types/static/workbook.html',
      title: '',
      documentElement: { lang: 'en', dataset: {}, style: {}, toggleAttribute() {} },
      createElement: makeEl,
      querySelector: (sel) => (sel === '[data-workbook-fullscreen]' ? standalone : null),
      querySelectorAll: () => [],
    },
  };

  vm.runInNewContext(code, sandbox);
  await flush();

  const panel = standalone.children.find((c) => c.tagName === 'SECTION');
  const status = standalone.children.find((c) => c.role === 'status');
  const iframe = panel.children.find((c) => c.tagName === 'IFRAME');
  const actions = panel.children.find((c) => c.className === 'workbook-actions');
  const [, retry, reload] = actions.children;
  const token = new URL(iframe.src).searchParams.get('workbookToken');
  const instance = 'aaaaaaaa-bbbb-cccc-dddd-eeeeeeeeeeee';
  const emit = (data) => {
    for (const fn of listeners.get('message') || []) {
      fn({ origin: 'https://dt-lean.example.org', source: frameWindow, data });
    }
  };

  emit({ workbook: 1, token, type: 'ready', project: 'DTBook', instance });
  const initMsg = posted.at(-1).msg;
  emit({ workbook: 1, token, instance, type: 'applied', operation: initMsg.operation, sequence: initMsg.sequence });
  await flush();

  emit({ workbook: 1, token, instance, type: 'dirty', sequence: 1 });
  emit({ workbook: 1, token, instance, type: 'draft', sequence: 1, source: '-- edited\n' });
  await flush();

  return {
    status: status.textContent,
    retryHidden: retry.hidden,
    reloadHidden: reload.hidden,
  };
}

const abortErr = new DOMException('The transaction was aborted.', 'AbortError');
const results = {
  abortCodeType: typeof abortErr.code,
  abortCode: abortErr.code,
  abortDomException: await runWriteFailure(abortErr),
  numericInvalidState: await runWriteFailure({ name: 'InvalidStateError', code: 11 }),
  quotaDomException: await runWriteFailure(new DOMException('Quota exceeded.', 'QuotaExceededError')),
  bookLimit: await runWriteFailure({ name: 'DraftError', code: 'book-limit' }),
  conflict: await runWriteFailure({ name: 'DraftError', code: 'conflict' }),
  unhandled,
};
console.log(JSON.stringify(results));
"""
        proc = subprocess.run(
            ["node", "--input-type=module", "-e", script, str(ROOT / "verso/static/workbook-views.mjs")],
            capture_output=True,
            text=True,
            check=True,
        )
        out = json.loads(proc.stdout)
        self.assertEqual(out["unhandled"], [])
        self.assertEqual(out["abortCodeType"], "number")
        self.assertEqual(out["abortCode"], 20)
        self.assertEqual(
            out["abortDomException"],
            {
                "status": "Autosave unavailable. Download your work from the editor.",
                "retryHidden": False,
                "reloadHidden": True,
            },
        )
        self.assertEqual(
            out["numericInvalidState"],
            {
                "status": "Autosave unavailable. Download your work from the editor.",
                "retryHidden": False,
                "reloadHidden": True,
            },
        )
        self.assertEqual(
            out["quotaDomException"],
            {
                "status": "Storage limit reached. Download your work from the editor or remove saved work.",
                "retryHidden": False,
                "reloadHidden": True,
            },
        )
        self.assertEqual(
            out["bookLimit"],
            {
                "status": "Storage limit reached. Download your work from the editor or remove saved work.",
                "retryHidden": False,
                "reloadHidden": True,
            },
        )
        self.assertEqual(
            out["conflict"],
            {
                "status": "Another tab saved a different version. Download this work from the editor before reopening.",
                "retryHidden": True,
                "reloadHidden": False,
            },
        )

    def test_license_checker_rejects_untracked_file(self):
        built_site = ROOT / "verso/site/html-multi"
        if not built_site.is_dir():
            self.skipTest("Built site not present")
        self.assertEqual(check_licenses.check(built_site), [])


if __name__ == "__main__":
    unittest.main()
