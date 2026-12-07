# 공개 전 출처·라이선스 점검

- 대상: `Maokami/lean4-dependent-types` 브랜치 `Maokami/lean4-deptypes-verso` 커밋 `0411417`(작업 트리 깨끗함). 저장소는 비공개이고 라이선스 파일이 없다(`gh api repos/Maokami/lean4-dependent-types` → `license: null`, `has_pages: false`, `has_discussions: false`).
- 확인일: 2026-12-07. 아래 표의 "열어 봄"은 그날 직접 내려받거나 열어 본 페이지다. 열지 못한 페이지는 그렇게 적었다.
- 이 문서는 법률 자문이 아니라 공개 판단을 위한 근거 정리다.

## 1. 결론

1. 원서 다섯 권과 국내 교재 한 권은 서지 인용, 절·쪽 번호, PDF 쪽 링크로만 쓰였다. 본문 번역이나 전재, 연습문제·코드 복제는 찾지 못했다(§2, §2.1의 대조). 저장소 공개를 막는 원서 저작권 문제는 없다.
2. PL(`Maokami/programming-languages`)과 `Maokami/textbook-template`에서 가져온 코드·문서는 모두 같은 소유자(`Maokami`)의 저작물이다. 이 저장소에 새 라이선스를 붙이는 데 제3자 허락은 필요 없다.
3. **공개 전 조치(반영함).** Pages 게시 전에 빌드 사이트가 싣는 MIT 라이브러리(KaTeX JS·CSS, Popper, Tippy, elasticlunr, fuzzysort), OFL-1.1 글꼴(KaTeX 글꼴), W3C 코드의 고지를 사이트에 표시해야 한다. `Sources.lean`에 Verso의 `{licenseInfo}` 블록과 unicode-input 고지를 넣었다.
4. **공개를 막지는 않지만 고칠 것(반영함).** `Sources.lean`의 Thompson 항목은 "공개 페이지에 조건이 없다"고 적었다. 그런데 배포 PDF의 표제지에 "© Simon Thompson, 1999 / Not to be reproduced"가 있다. 쪽 링크만 쓰므로 판정은 바뀌지 않는다. 다만 문장은 이 고지에 맞게 고친다.
5. **저장소 라이선스: owner 결정 완료(PM item 135, 2026-12-07).** 공개 교재 3종과 같게 글(원고·번역·용어집·문서)은 CC BY 4.0(`LICENSE-CONTENT`), 코드(Lean 블록·시작 파일·Python·JS·workflow)는 Apache-2.0(`LICENSE`)이다. 외부 기여는 같은 조건으로 받는다(inbound = outbound). 처음에는 LICENSE 없이 공개하기로 했으나, 이 결정으로 대체됐다. 원서·자산 이용 조건 점검 결과와 충돌하는 부분은 없다(§4.2).
6. **커밋 이력의 이메일: owner 결정 완료(2026-12-07).** 이력을 다시 쓰거나 별도 공개 저장소를 만들지 않고, 현재 이력 그대로 이 저장소를 공개한다.

## 2. 출처별 표

| 출처 | 이 교재에서의 사용 | 이용 조건과 근거 링크·확인일 | 판정 | 조치 |
|---|---|---|---|---|
| Samuel Mimram, *Program = Proof*, 저자 PDF 2026-12-03 편집본(527쪽) | 주교재. 각 장의 Sources and Formalization과 `Sources.lean`에 절 번호, 정리 번호(예: Lemma 4.2.5.7), `course.pdf#page=N` 링크 121곳. 7장은 Figure 1.1의 불 조건식 조각을 같은 규칙(if-true, if-false, 조건 합동)으로 다시 정의하지만 기호·문장은 이 책의 것이다. 원서 PDF를 저장소나 사이트에 싣지 않는다. | [강의 페이지](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/) 열어 봄: "The course notes are available here. You can order a printed copy on Amazon." 이용 조건 문구는 없다. [PDF](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf) 내려받음: SHA-256 `65a2e7e065e4150dfb56f7c7bc3e0219b0bb31a87623537b4d08c5b446fa5d7e`로 원고에 적힌 판본과 같다. 전문에서 copyright·license·Creative Commons 문구를 찾지 못했다. 2026-12-07 | 공개 가능 | 없음. 번역·전재 허가가 없으므로 앞으로도 쪽 링크와 요약만 쓴다. |
| Benjamin C. Pierce, *Types and Programming Languages*(MIT Press, 2002) | 7–16장에서 절 번호(§3.5, §9.3, §12.1, §23.3, §30.1 등)와 규칙 이름 E-IfTrue·E-IfFalse·E-If 인용. [저자 사이트의 목차 PDF](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) 링크 20곳. 원서 예제·연습문제 복제는 찾지 못했다. 예를 들어 7장 예 7.1의 항은 TAPL §3.5의 예와 다르다. | 목차 PDF 열어 봄(6쪽, 이용 조건 문구 없음). [MIT Press 도서 페이지](https://mitpress.mit.edu/9780262303828/types-and-programming-languages/)와 [권리·허가 페이지](https://mitpress.mit.edu/rights-permissions/)는 이날 HTTP 403으로 열지 못했다. `Sources.lean`의 "전문 재배포 허가 없음" 서술은 이번에 다시 확인하지 못했다. 2026-12-07 | 공개 가능 | 없음. 규칙 이름과 정리 이름은 사실 인용이고, 증명 문장은 이 책이 썼다. |
| Rob Nederpelt·Herman Geuvers, *Type Theory and Formal Proof*(CUP, 2014) | 1·8–10·12·14–20장에서 절 번호(§2.4, §5.2, §6.1–2, §9.5–9 등). 출판사 앞부분 PDF의 목차·판권면 쪽 링크 28곳. | [앞부분 PDF](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=4) 열어 봄. 판권면: "© Rob Nederpelt and Herman Geuvers 2014. This publication is in copyright. Subject to statutory exception and to the provisions of relevant collective licensing agreements, no reproduction of any part may take place without the written permission of Cambridge University Press." 2026-12-07 | 공개 가능 | 없음. 복제하는 부분이 없고 출판사 PDF는 링크만 한다. |
| Daniel P. Friedman·David Thrane Christiansen, *The Little Typer*(MIT Press, 2018) | 5·21장과 `Sources.lean`에서 장·쪽 번호. 21장은 Pie의 `claim`/`define`·`the`를 Lean 선언과 대조한다. 인용한 Pie 식은 `(the Nat (add1 4))` 하나뿐이다. 예제(`plusTwo`·`fitsTwoMore`·`tally`)와 문답은 이 책이 썼고 원서의 대화체 문답을 옮기지 않았다. | [저자 사이트](https://thelittletyper.com/) 열어 봄: 판매처, Pie 설치법, 정오표만 있고 이용 조건 문구는 없다. [ETH 도서관 목차 PDF](https://toc.library.ethz.ch/objects/pdf03/e01_978-0-262-53643-1_01.pdf) 열어 봄: 목차뿐이다. [MIT Press 도서 페이지](https://mitpress.ublish.com/book/the-little-typer)는 연결 시간 초과, 권리 페이지는 403. 2026-12-07 | 공개 가능 | 없음. |
| Simon Thompson, *Type Theory and Functional Programming*(Addison-Wesley, 1991) | 2장과 `Sources.lean`에서 4장 인쇄본 72·76쪽 인용. 저자 PDF `#page=89` 링크. | 저자 페이지 [TTFP](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/)는 이 환경에서 연결 거부. 검색 결과 요약에 따르면 이 페이지는 절판을 알리고 원판을 무료로 받을 수 있다고 적는다(본문 직접 확인은 못 함). 같은 1999년 PDF 사본([Cornell 강의 사본](https://www.cs.cornell.edu/courses/cs4860/2019fa/Thompson-type-theory))을 열어 표제지를 확인했다: "© Simon Thompson, 1999 / Not to be reproduced". 2026-12-07 | 조건부 가능(쪽 링크만 유지) | `Sources.lean`의 "The public pages do not state detailed conditions…" 문장을 표제지 고지에 맞게 고친다. 한국어 번역도 함께 고친다. 공개 차단 사유는 아니다. |
| 오학주, 『프로그래밍 언어의 원리』(고려대 PL 연구실, 2022-09-07 초고 PDF) | `verso/term-evidence.json`의 번역어 근거 4건(생성자 §2.1 56쪽, 구조적 귀납법·귀납가정 §1.3 25–26쪽, 추론 규칙 §3.2.2 95–96쪽). 용어 하나와 위치만 기록하고 문장은 인용하지 않는다. 사이트 본문에는 나오지 않는 편집 데이터다. | [PDF](https://prl.korea.ac.kr/courses/cose212/2025/pl-book.pdf) 내려받음(258쪽). 표제지: "This draft book may contain errors. Please let me know … if you find any errors". 전문에서 copyright·license·저작권 문구를 찾지 못했다. 네 위치는 해당 쪽에서 용어가 나오는 것을 확인했다. 2026-12-07 | 공개 가능 | 없음. 정의문을 옮겨 싣지 않는 현재 방식을 유지한다. |
| TTA 정보통신용어사전, 이광근 교재 사이트(`terms.tta.or.kr`, `kwangkeunyi.snu.ac.kr`) | 현재 근거 항목은 없다. 번역 워크플로 `.github/workflows/korean-translation.md`의 web-fetch 허용 도메인으로만 등록되어 있다. | 이용 조건은 확인하지 않았다(현재 사용 없음). | 공개 가능 | 앞으로 근거를 추가할 때도 용어와 위치만 적고 정의문은 옮겨 싣지 않는다는 규칙을 `docs/korean-translation.ko.md`에 둔다(선택). |
| `Maokami/programming-languages`(PL) | 이전 문서 `docs/pl-alignment.ko.md`의 판정대로 Python 도구(`build_site.py`, `editions.py`, `passages.py`, `korean_site.py`, `translation.py`, `scripts/*` 등), `verso/static/*.js|css`, `Disclosure.lean`, gh-aw 프롬프트(`.github/workflows/*.md`), `term-evidence.json`의 공통 항목을 경로만 바꾸거나 맞춰 바꿔 가져왔다. PL의 IMP Lean 개발(`verso/PLBook/IMP/`)과 vendored marked, 슬라이드 자산은 가져오지 않았다. | `gh api repos/Maokami/programming-languages`: 공개, `license: null`, 저장소 라이선스 API는 404다. 디렉터리 라이선스로는 `verso/PLBook/IMP/LICENSE.md`(GNU LGPL 2.1, IMP 개발에만 해당)와 `verso/static/marked-LICENSE.md`, 슬라이드 폰트·reveal.js 라이선스가 있다. 기여자는 `Maokami`, `github-actions[bot]`, `maokami-pl-textbook[bot]`뿐이다. 2026-12-07 | 공개 가능 | 같은 소유자이므로 이 저장소의 라이선스로 다시 배포할 수 있다. 일관성을 위해 PL에도 같은 라이선스를 두기를 권한다(§4). |
| `Maokami/textbook-template` v0.3.0 `verso-translated` | `.copier-answers.yml`, `.github/CODEOWNERS`, `book.json`, `ISSUE_TEMPLATE/correction.md`, `pull_request_template.md`, `check_template_drift.py`, `template-manifest.json`을 렌더했다. | 비공개 저장소, `license: null`, 소유자 `Maokami`. 2026-12-07 | 공개 가능 | 템플릿 쪽에 기여 라이선스 문구를 넣을 경우 이 저장소는 템플릿 갱신으로 받는다(§4). |

### 2.1 본문 대조(번역·근접 의역 여부)

`Sources.lean`과 `docs/curriculum.ko.md` §5는 "연습, 정리 진술, 증명, Lean 답안은 이 책이 직접 작성했고 원서의 코드와 연습문제를 옮겨 싣지 않았다"고 밝힌다. 옛 README와 옛 `docs/sources.md`(커밋 `c53a6bc` 직전)도 같은 문장을 적었다. 다음 대조로 확인했다.

- **기계 대조(Mimram 전문).** 영어 원고 `verso/DTBook/Ch01–21.lean` 전체에서 8단어 연속 일치를 Mimram PDF 전문과 비교했다. 일치는 12건이었고 모두 상투구("a proof by induction on the derivation of", "a proof of A and a proof of B")나 TAPL 서지 문자열이었다. 같은 방법으로 Thompson PDF와 비교한 일치는 3건이었고 모두 상투구였다. TTFP 앞부분 PDF와의 일치는 0건이었다.
- **1장.** 정의 1.1–1.2는 Lean의 `Prop`과 `→` 규칙을 설명한다. 연습 1.1–1.5(`composeTerm` 등)는 Lean 전술·오류 메시지를 다루는 이 책 고유의 문제다. Mimram §0.2·§2.2.4는 개념의 출처로만 인용된다.
- **7장.** 문법과 세 규칙은 Mimram Figure 1.1(p. 35)의 불·조건식 조각, 그리고 TAPL §3.5와 같은 내용이다. 표준 정의이고 출처를 밝혔다. 정의 7.1–7.2의 설명, 예 7.1의 항 `if (if F then F else T) then F else T`, 보조정리 7.2("No shortcut"), 결정성 증명의 서술은 Mimram p. 34–36의 문장과 겹치지 않는다. Mimram 해당 쪽은 OCaml 구현(정수·덧셈 포함)이 중심이다.
- **13장.** `Good`(정의 13.2)은 Mimram §4.2.5의 R_A(p. 193–195: 타입 유도와 정규화를 포함하는 집합)와 정의 방식이 다르다. 타입 조건을 빼고 값에 대한 양화로 바꿨다. 보조정리 13.1–13.3과 정리 13.5의 대응은 Sources 절에 정리 번호로 밝혀 두었다. 증명 문장은 원문과 겹치지 않는다.
- **15장.** 람다 큐브를 불 세 개의 구성(`poly`·`operator`·`family`)과 형성 규칙으로 Lean에 옮긴 정식화와 연습 15.1–15.5는 이 책 고유다. TTFP §6.1–2는 개념 출처다. TTFP 본문은 열람할 수 없어 문장 대조는 하지 못했다(§5).
- **17장.** βδ 축약(`Red`), 경로, 합류로 정의한 변환과 연습 17.1–17.5는 이 책의 작은 코어(이름 `c₀`, `U₀`)에 맞춘 문제다. 원서 연습문제의 형태가 아니다.
- **21장.** 앞 표의 The Little Typer 항목을 보라.

판단: 근접 의역이나 번역 문단은 찾지 못했다. 원고의 자기 서술은 확인 범위 안에서 사실과 맞는다.

## 3. 코드·자산 라이선스 표

빌드 결과 `verso/site/html-multi`(약 12 MB)에 실리는 것과 저장소에 있는 것을 나눴다.

| 항목 | 위치 | 라이선스와 근거(2026-12-07) | 의무 | 판정 | 조치 |
|---|---|---|---|---|---|
| Lean 4 | 툴체인(`lean-toolchain` v4.36.0) | Apache-2.0(`gh api repos/leanprover/lean4`) | 배포하지 않음. Lean으로 쓴 자기 코드에는 의무가 없다. | 공개 가능 | 없음 |
| Verso와 Lake 의존성 | `verso/.lake/packages/`(gitignore, 저장소에 없음) | verso·subverso·illuminate·plausible는 Apache-2.0, Cli·MD4Lean은 MIT(각 패키지 `LICENSE` 확인) | 소스를 재배포하지 않는다. 생성 HTML의 Verso 출력 코드는 아래 자산 항목이 맡는다. | 공개 가능 | 없음 |
| KaTeX 0.16.22 JS·CSS | 사이트 `-verso-data/katex/katex.js`, `katex.css` | MIT("Copyright (c) 2013-2020 Khan Academy and other contributors") | MIT: 사본에 저작권·허가 고지를 포함한다. | 조건부 가능 | `{licenseInfo}`와 `THIRD-PARTY-NOTICES.txt` |
| KaTeX 글꼴 0.16.22(TTF·WOFF·WOFF2 각 20개) | 사이트 `-verso-data/katex/fonts/` | **SIL OFL 1.1.** TTF 20개의 `name` 테이블이 모두 OFL 1.1을 적는다. 권리자는 "Copyright (c) 2009-2010, Design Science, Inc."와 "Copyright (c) 2014-2018 Khan Academy"이고, Reserved Font Name은 `KaTeX_AMS`·`KaTeX_Main` 등 12개 계열이다. Verso의 라이선스 목록(`{licenseInfo}`)에는 글꼴 항목이 없다. | OFL 조건 2: 복제본에 저작권 고지와 라이선스를 포함한다. 조건 5: OFL로 배포한다. | 조건부 가능 | 빌드가 `OFL-1.1-KaTeX-fonts.txt`(권리자·RFN·OFL 전문)를 사이트 루트와 `-verso-data/katex/fonts/OFL.txt`에 싣는다. `check_study.py`가 TTF마다 저작권과 계열 이름을 읽어 이 파일과 대조한다. |
| Popper.js 2.11.8, Tippy.js | 사이트 `-verso-data/` | MIT(Verso `VersoManual/LicenseInfo/Licenses.lean`, `vendored-js/*/LICENSE`). 배포 min 파일의 헤더는 Popper가 "MIT License" 한 줄이고 Tippy는 고지가 없다. | 같음 | 조건부 가능 | 같음 |
| elasticlunr 0.9.5 | 사이트 `-verso-search/elasticlunr.min.js` | MIT. 배포 파일 머리말은 "Copyright (C) 2017 Oliver Nightingale, Copyright (C) 2017 Wei Song"이다. 0.9.5 패키지 LICENSE는 "Copyright (C) 2013 by Oliver Nightingale"와 "Copyright (C) 2015 by Wei Song"이다. Verso의 `{licenseInfo}`는 "2017 Wei Song"만 싣는다. | MIT: 모든 권리자 고지를 보존한다. | 조건부 가능 | `THIRD-PARTY-NOTICES.txt`에 두 계보의 권리자와 패키지 LICENSE 원문을 싣고 검사한다. |
| fuzzysort 3.1.0 | 사이트 `-verso-search/fuzzysort.min.js` | MIT("Copyright (c) 2018 Stephen Kamenar"). `-verso-search/licenses.md`에도 전문이 있다. | 같음 | 조건부 가능 | `{licenseInfo}`와 `THIRD-PARTY-NOTICES.txt` |
| W3C ARIA APG combobox 파생 코드 | 사이트 `-verso-search/search-box.js` | W3C Software and Document License 2023(SPDX `W3C-20150513`). 조건 1은 "The full text of this NOTICE in a location viewable to users"이다. Verso의 `{licenseInfo}`와 `-verso-search/licenses.md`는 허가 조건만 싣고 면책·상표·권리 귀속 조항이 없다. | 전문(허가 조건, 면책 두 단락, 이름·상표 사용 제한과 저작권 귀속)을 사용자가 볼 수 있는 위치에 둔다. | 조건부 가능 | `THIRD-PARTY-NOTICES.txt`에 파생 고지와 공식 2023 전문을 싣는다(PL #117 `baaae40`과 같은 블록). Sources 부록에서 링크하고, `check_study.py`가 공식 원문(`verso/third-party/reference/W3C-2023.txt`)과 대조한다. |
| `@leanprover/unicode-input` 0.1.9와 그 컴포넌트 | 사이트 `-verso-search/unicode-input*.min.js` | 출처 `leanprover/vscode-lean4`, Apache-2.0(`gh api`). Verso의 `LicenseInfo` 목록에는 없다. | Apache-2.0: 재배포 시 라이선스 사본 제공 | 조건부 가능 | Sources 페이지에 한 줄 고지와 Apache-2.0 링크를 둔다. Verso 상류에 누락을 알릴 수 있다(선택). |
| 이 교재의 정적 파일 | `verso/static/*.js|css`(941줄) | PL에서 가져온 소유자 코드. 제3자 저작권 헤더가 없다(`git ls-files`의 copyright·SPDX·"licensed under" 검색 결과는 `Sources.lean`뿐). | — | 공개 가능 | 저장소 코드 라이선스로 덮는다. |
| Cloudflare Turnstile | `composer.js`가 `READER_INTAKE_ENDPOINT`를 설정했을 때만 `challenges.cloudflare.com`에서 불러온다(번들 아님). | Cloudflare 서비스 약관 적용. 내용은 확인하지 않았다. | 서비스 이용자(소유자)의 약관 준수와 개인정보 고지 | 조건부 가능(기능을 켤 때) | 접수 기능을 켤 때 개인정보 처리 안내를 둔다. 기본값(GitHub 이슈 화면)에는 해당 없음. |
| live.lean-lang.org | `workbook.js`가 시작 파일을 URL 해시로 넘겨 iframe으로 연다(링크·임베드). | 서비스 이용 조건은 확인하지 않았다. | — | 공개 가능 | 없음 |
| gh-aw 생성 워크플로 | `.github/workflows/*.lock.yml`, `.github/aw/actions-lock.json` | gh-aw·gh-aw-firewall은 MIT(`gh api`). lock 파일은 컴파일러가 생성한 설정이며 액션은 SHA로 참조만 한다. 라이브러리 소스를 싣지 않는다. | — | 공개 가능 | 없음 |
| GitHub Pages | 게시처 | [GitHub Pages limits](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits) 열어 봄: 사이트 1 GB, 월 100 GB 소프트 한도, 온라인 사업·전자상거래용 무료 호스팅 금지, 비밀번호·카드 번호 같은 민감한 거래 금지 | 교재 사이트는 해당 금지 용도가 아니다. | 공개 가능 | 없음 |

## 4. LICENSE 결정과 공개 전 체크리스트

### 4.1 PL의 현재 상태

PL은 공개 저장소이지만 저장소 라이선스가 없다. 그래서 기본적으로 모든 권리가 소유자에게 있고, 독자에게는 GitHub 이용약관이 허용하는 열람과 포크만 남는다. 디렉터리 단위 라이선스는 IMP 개발의 LGPL-2.1과 vendored marked·슬라이드 자산의 라이선스뿐이다. owner는 처음에 LICENSE 없이 공개하기로 했다가, PM item 135에서 공개 교재 3종에 같은 라이선스를 붙이기로 바꿨다(2026-12-07).

### 4.2 채택한 구성

| 파일 | 대상 | 라이선스 | 이유 |
|---|---|---|---|
| `LICENSE` | 코드: 원고의 ```` ```lean ```` 코드 블록, 사이트가 내보내는 `lean/chapter-NN.lean` 시작 파일, 블록 밖의 Lean 선언과 실행 파일(`verso/DTBook/Disclosure.lean`, `verso/Main.lean`, `verso/MainKo.lean`, `verso/DTBook/Korean.lean`, 각 `.lean` 파일의 `import`·`open`·메타데이터 줄), `verso/*.py`, `verso/static/`, `verso/lakefile.toml`, `scripts/`, `tests/`, `.github/` | Apache-2.0 | Lean 4, Verso, vscode-lean4와 같다. 학습자가 풀이 코드를 자유롭게 재사용할 수 있다. 게시된 사이트에는 `LICENSE.txt` 사본이 함께 올라가고, 시작 파일마다 `SPDX-License-Identifier: Apache-2.0` 머리 주석이 붙는다(Apache-2.0 §4(a)). |
| `LICENSE-CONTENT` | 글: `verso/DTBook/ChNN.lean`과 `Translations/ChNN.lean`의 산문·수식·연습문제 설명, 서문과 부록의 문장, `docs/`, `feedback/`, README 같은 문서, 원고와 함께 쓰는 데이터 `verso/term-evidence.json` | CC BY 4.0 | 번역·개작 기여와 강의 재사용을 허락하면서 출처 표시를 요구한다. 사이트에는 `LICENSE-CONTENT.txt` 사본과 장 하단 고지가 있다. |
| README의 "라이선스" 절 | 위 구분 | — | `.lean` 파일 하나에 글과 코드가 섞여 있으므로 "Lean 선언과 코드 블록은 Apache-2.0, 그 밖의 문장은 CC BY 4.0"이라고 명시한다. 제외 대상도 적는다: 인용한 원서(이 저장소에 포함되지 않음), Verso가 사이트에 싣는 제3자 자산(각자의 라이선스, 사이트의 라이선스 목록 참조). |

### 4.3 공개 전 체크리스트

1. [x] **반영함:** `LICENSE`(Apache-2.0 전문)와 `LICENSE-CONTENT`(CC BY 4.0 전문, GitHub 라이선스 API 원문)를 추가했다. README 「라이선스」 절, 사이트 Sources 부록의 「Licence of this book」 절, 영·한 서문에 구분을 적었다.
2. [x] **(필수, Pages 전, 2f2f82e 다음 커밋에서 반영)** `verso/DTBook/Sources.lean` 끝에 `# Open-Source Components` 절과 `{licenseInfo}`를 넣는다(Verso 사용자 안내 `doc/UsersGuide/Basic.lean`의 Dependencies 절과 같은 방식). 부록(용어집, Sources and Licences)은 두 판이 함께 쓰는 영어 페이지 `sources/index.html` 하나이며, 한국어 서문도 이 페이지로 연결한다. unicode-input(Apache-2.0) 한 줄을 손으로 덧붙인다. `lake build && python3 build_site.py` 뒤 사이트에 KaTeX, Popper.js, Tippy.js, elasticlunr.js, fuzzysort, W3C 고지가 보이는지 본다.
3. [x] (반영함) `Sources.lean`의 Thompson 문장을 표제지 고지("© Simon Thompson, 1999. Not to be reproduced")에 맞게 고친다. 영어 정본을 먼저 고치고 한국어판은 번역 절차를 따른다.
4. [x] **반영함:** 기여 조건은 두 교재 공통 정본 문구로 적었다. 적용 시점은 **제출할 때**다. 영어는 “By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.”이다. 한국어는 “기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다.”이다. 이 문구를 README, 사이트 하단 고지, Sources 부록, 작성 창의 제출 버튼 위, PR 양식, 정정 Issue 양식(렌더되는 본문)에 넣었다. 두 양식의 승인 예외는 `template-overrides.json`에 있다.
5. [ ] PL·컴파일러 검증 교재에도 같은 구성을 둔다(PM item 135, 다른 저장소 소관). 이 저장소의 상당 부분이 PL 코드의 사본이므로, 두 저장소의 조건을 맞춰 두면 혼선이 없다.
6. [x] **결정 완료:** 커밋 이력(작성자 이메일 포함)을 그대로 두고 공개한다. 이력 재작성이나 별도 공개 저장소는 만들지 않는다. 확인한 범위: 300 KB를 넘는 blob은 없고, 이력의 비텍스트 파일은 `.gitkeep`, `tools/browser/index.html` 등 직접 작성 파일뿐이며 원서 PDF나 vendored 라이브러리는 없다.
7. [ ] 공개 직후 GitHub secret scanning 결과를 확인한다. 워크플로는 이름으로만 secret을 참조한다(`ANTHROPIC_API_KEY`, `TEXTBOOK_APP_PRIVATE_KEY` 등).
8. [ ] Pages: 변수 `PAGES_ENABLED=true`(`.github/workflows/pages.yml:46`). Discussions를 켜고 `DISCUSSIONS_*` 변수를 설정한다. 사이트 안 접수(Cloudflare)를 켤 때는 개인정보 안내를 둔다.

## 5. 확인하지 못한 것

- MIT Press의 [권리·허가 페이지](https://mitpress.mit.edu/rights-permissions/)와 [TAPL 도서 페이지](https://mitpress.mit.edu/9780262303828/types-and-programming-languages/)는 HTTP 403이었다. [The Little Typer 출판사 페이지](https://mitpress.ublish.com/book/the-little-typer)는 시간 초과였다. `Sources.lean`의 MIT Press 관련 서술(재배포 허가 없음, 번역·전재 신청 절차 안내)은 이번에 다시 확인하지 못했다. 쪽 인용만 하므로 판정에는 영향이 없다.
- Thompson의 저자 페이지(`www.cs.kent.ac.uk`)와 Kent 기관 저장소(`kar.kent.ac.uk/20998`)는 이 환경에서 열리지 않았다. 표제지 고지는 Cornell 강의 사이트의 같은 1999년 PDF 사본으로 확인했다. 저자 페이지 문구("now out of print… free from here")는 검색 결과 요약으로만 보았다.
- TAPL, The Little Typer, TTFP의 본문은 열람할 수 없었다. 따라서 이 세 권과는 문장 대조를 하지 못했다. 대조는 원고의 서술, 정의 형태, 연습문제가 Lean 고유인지만 보았다. TTFP는 앞부분 PDF(목차·서문)와만 기계 대조했다.
- 기계 대조는 영어 정본만 대상으로 했다. 한국어판은 영어 정본의 번역이므로 따로 하지 않았다. 옛 mkdocs 한국어 원고(이력에만 있음)가 Mimram 등을 한국어로 옮긴 부분이 있는지는 언어가 달라 기계 대조할 수 없었다. 옛 `docs/sources.md`의 "번역해 싣지 않았다"는 서술과 장당 21–56줄인 분량만 확인했다.
- Cloudflare Turnstile과 live.lean-lang.org의 서비스 약관은 읽지 않았다.
- 봇 계정(`github-actions[bot]`, App)과 AI 워크플로가 작성한 커밋의 저작권 귀속은 법적으로 정리되지 않은 영역이다. 이 문서는 소유자가 이를 자기 저작물로 라이선스한다는 전제로 판단했다.

### 4.4 라이선스와 점검 결과의 관계

- 원서(Mimram, TAPL, TTFP, The Little Typer, Thompson, 오학주)는 이 저장소에 들어 있지 않다. 이 교재는 서지, 절·쪽 번호, 링크만 쓴다. 그래서 CC BY 4.0이 원서의 표현에 미치지 않는다. Thompson PDF의 "Not to be reproduced" 고지와도 충돌하지 않는다.
- Verso가 사이트에 싣는 제3자 코드와 글꼴(KaTeX JS·CSS, Popper, Tippy, elasticlunr, fuzzysort는 MIT, KaTeX 글꼴은 OFL-1.1, W3C 파생 코드는 W3C, unicode-input은 Apache-2.0)은 각자의 조건을 따른다. 저장소 `LICENSE`의 대상이 아니다. 고지는 사이트 부록의 `{licenseInfo}`에 있다.
- PL과 textbook-template에서 가져온 코드와 문서는 같은 소유자의 저작물이라, 이 저장소의 조건으로 다시 내놓는 데 제약이 없다.
- `term-evidence.json`의 근거 항목은 외부 문헌의 서지와 URL이다. 인용 문장은 담고 있지 않다.

### 4.5 Verso 상류의 고지 누락과 교재 쪽 보충

사이트에 실리는 제3자 자산은 Verso 빌드가 복사한다. 고지는 Verso의 `{licenseInfo}`(`VersoManual/LicenseInfo/Licenses.lean`, v4.36.0)가 만든다. 그런데 이 목록에는 다음 세 누락이 있다.

1. KaTeX 글꼴(OFL 1.1)이 목록에 없다. KaTeX 항목은 JS·CSS의 MIT 고지뿐이다.
2. elasticlunr 항목에 "Copyright (C) 2017 by Wei Song"만 있다. 0.9.5 패키지 LICENSE의 2013 Oliver Nightingale, 2015 Wei Song 고지와, 배포 파일 머리말의 2017 Oliver Nightingale 고지가 빠졌다.
3. W3C combobox 항목이 W3C 2023 라이선스의 허가 조건만 싣는다. 보증·손해 면책, 이름·상표 사용 제한, 저작권 귀속 조항이 빠졌다. 같은 Verso가 싣는 `-verso-search/licenses.md`도 마찬가지다.

그래서 이 교재는 `verso/third-party/`의 `THIRD-PARTY-NOTICES.txt`와 `OFL-1.1-KaTeX-fonts.txt`를 빌드 때 사이트에 함께 싣는다. Sources 부록에서도 이 두 파일을 연결한다. 이 세 누락은 Verso 상류(leanprover/verso)에 알릴 대상이며, 상류가 고치더라도 교재 쪽 보충은 유지해도 무방하다. `check_study.py`가 하는 일은 다음과 같다.

- 글꼴 파일 60개의 집합을 고정한다. 글꼴이 하나라도 더해지거나 빠지면 실패한다.
- TTF마다 저작권과 Reserved Font Name을 OFL 고지와 대조한다.
- 고지의 OFL·MIT·W3C 전문을 `verso/third-party/reference/`의 공식 원문과 비교한다. 조항이 하나라도 빠지면 실패한다.
- Verso가 새 자산을 싣기 시작하면, 그 라이선스가 이 파일에 기록될 때까지 실패한다.

`tests/test_build_site.py`는 재검토에서 확인된 변이(OFL 조항 2 삭제, elasticlunr 허가·면책 삭제, 미등록 글꼴 추가, TTF 전부 삭제, W3C 면책 삭제)가 모두 거절되는지 고정한다.
