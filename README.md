# 만들며 배우는 의존 타입: 단순 타입 언어에서 검증된 타입 검사기까지

영어 정본 제목은 _Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4_이다. 신호 판독기라는 작은 언어를 Lean 4로 직접 만들며 배운다. 실행 의미론과 타입 안전성에서 출발해 값에 의존하는 타입(의존 함수, 의존 쌍, 동일성과 수송)을 더하고, 마지막에 양방향 타입 검사기를 짓고 그 성공 응답이 타입 규칙의 유도임을 증명한다.

교재는 영어 정본 4부 11장과 같은 구조의 한국어판으로 이루어진다. 1부(1–3장)는 단순한 언어의 실행과 타입, 2부(4–7장)는 값에 의존하는 타입(타입 안의 계산, 의존 함수, 의존 쌍, 동일성과 수송), 3부(8–9장)는 양방향 타입 검사기와 그 건전성을 다룬다. 4부(10–11장)는 자연수와 귀납, 합류성과 의존 언어의 실행 안전성을 다룬다.

신호 판독기라는 예 하나가 1장부터 9장까지 자란다. 본문의 Lean 정의와 정리는 모두 Verso 빌드에서 검사된다. 장마다 연습 시트, 과제 시트, 해답이 별도의 Lean 파일로 장 아래 패널에 있고, 출처는 본문이 쓰는 자리에서 밝히며 [원서와 이용 조건](verso/DTBook/Sources.lean)에 모은다. [교재 원고](verso/DTBook.lean) · [용어집](verso/DTBook/Glossary.lean)

[시리즈 포털](https://maokami.github.io/) · [공개 교재(영어)](https://maokami.github.io/lean4-dependent-types/) · [한국어판](https://maokami.github.io/lean4-dependent-types/ko/) · [독자 이용 안내](docs/reader-guide.ko.md)

[한국어 첫 실습](https://maokami.github.io/lean4-dependent-types/ko/#first-exercise) · [영어 첫 실습](https://maokami.github.io/lean4-dependent-types/#first-exercise)

단순 언어의 진행·보존·타입 안전성과 타입이 있는 닫힌 항의 약정규화, 의존 언어의 약화·치환을 증명한다. 비교·합성·검사의 성공은 각각 변환이나 타입 유도를 정당화한다. 거절만으로는 유도가 있는지 결정할 수 없다. 11장은 합류성을 증명하고, 검사에 성공한 닫힌 항이 유한 번 실행 뒤 막히지 않으며 완료된 비교의 불일치가 변환 불가능성을 뜻함을 보인다. 주석 없는 `(λx. x) true`는 불 타입으로 유도되지만 검사기가 거절하므로, 주석 없는 입력에 대한 완전성은 거짓이다. 적절한 주석과 충분한 연료 아래에서의 완전성, 의존 언어의 정규화, 변환의 결정 가능성, 일관성은 이 책에서 증명하지 않는다. 각 결과의 근거와 세 응답의 뜻은 [9장 보증 지도](https://maokami.github.io/lean4-dependent-types/ko/chapter-09/#ch09-v2-s7)에서 확인할 수 있다.

영어 9장을 기준으로 한국어판을 장마다 대조해 게시한다. [한국어판 읽기와 번역 절차](docs/korean-translation.ko.md)

읽다가 막히면 [질문하기](https://github.com/Maokami/lean4-dependent-types/discussions/categories/q-a)(Discussions Q&A)에 글을 남긴다. 장 페이지의 질문·의견 창에서도 문단을 인용해 바로 질문하거나 정정을 제안할 수 있다. [정정 제안](https://github.com/Maokami/lean4-dependent-types/issues/new?template=correction.md) · [직접 PR로 고치기](docs/feedback-maintenance.ko.md#사람이-직접-고치는-경우)

## 빌드

[elan](https://lean-lang.org/install/)과 Python 3.12가 필요하다. Lean과 Verso 버전은 `verso/lean-toolchain`(v4.36.0)과 `verso/lake-manifest.json`에 고정했다.

```sh
cd verso
lake build
python3 build_site.py
python3 -m http.server 8042 --bind 127.0.0.1 --directory site/html-multi
```

로컬 브라우저에서 [교재 첫 화면](http://127.0.0.1:8042/)을 연다. 한국어판은 `ko/index.html`이다. 한 장만 검사하는 방법과 번역·학습 링크 검사는 [Verso 빌드 안내](verso/README.md)에 있다.

## 검증과 자동화

Pull request마다 Actions가 Lean 빌드, 사이트 생성, 번역 대응, 연습문제와 풀이의 대응, Python 테스트, 템플릿 드리프트를 검사한다. 독자 의견, 한국어 번역 갱신, PR 수정 요청, Issue·PR 정리는 gh-aw로 컴파일한 Continuous AI 워크플로가 맡는다. 트리거, 예약, 권한, 상한과 활성화에 필요한 설정은 [Continuous AI 안내](docs/continuous-ai.ko.md)에 있다. secret·variable·GitHub App 설정은 [저장소 설정 안내](docs/repository-setup.ko.md)를 따라 `python3 scripts/setup_repository.py`로 한 번에 한다. 사용량 한도에 도달했을 때는 [수동 검토·재개 안내](docs/review-recovery.ko.md)를 따른다.

이 저장소와 교재 사이트는 공개다. `main`에 병합된 원고는 `Publish textbook`(`pages.yml`)이 [GitHub Pages](https://maokami.github.io/lean4-dependent-types/)에 다시 게시한다. 장 페이지의 질문·의견 창은 PL 교재와 같은 접수 Worker를 쓴다. 운영과 중단 방법은 [사이트 접수 운영](docs/reader-intake.ko.md)에 있다. PL 교재와 이 교재의 구조 대조와 이전 판단은 [대조 문서](docs/pl-alignment.ko.md)에 있다.

## 기여와 라이선스

본문은 [CC BY 4.0](LICENSE-CONTENT), 코드는 [Apache-2.0](LICENSE)이다. 파일이나 절에 따로 적은 경우와 아래 제3자 자료는 예외다. 게시된 사이트에도 두 전문(`LICENSE.txt`, `LICENSE-CONTENT.txt`)과 장마다 하단 고지가 있고, 내려받는 Lean 시트 파일은 `SPDX-License-Identifier: Apache-2.0` 머리 주석을 단다.

| 라이선스 | 경로 |
|---|---|
| CC BY 4.0 (본문) | `verso/DTBook/ChNN.lean`과 `verso/DTBook/Translations/ChNN.lean`의 산문·수식·연습문제 설명, 서문(`verso/DTBook.lean`, `Translations/home.html`의 문장), 부록(`verso/DTBook/Glossary.lean`, `verso/DTBook/Sources.lean`)의 문장, `docs/`, `feedback/`, `README.md`, `AGENTS.md`, `verso/README.md` 같은 문서, 원고와 함께 쓰는 데이터(`verso/term-evidence.json`) |
| Apache-2.0 (코드) | 원고 안 ```` ```lean ```` 코드 블록, 사이트가 내보내는 Lean 시트 파일(`lean/chapter-NN-{exercise,homework,solutions}.lean`), 블록 밖의 Lean 선언과 실행 파일(`verso/DTBook/Disclosure.lean`의 Verso 확장, `verso/Main.lean`, `verso/MainKo.lean`, `verso/DTBook/Korean.lean`과 각 `.lean` 파일의 `import`·`open`·메타데이터 줄), `verso/*.py`, 직접 작성한 `verso/static/`의 JS·CSS, `verso/lakefile.toml`, `scripts/`, `tests/`, `.github/`의 workflow·gh-aw 원본·스크립트·템플릿 |

제3자 자료는 원래 라이선스를 유지한다. 저장소에는 제3자 코드를 두지 않는다. Verso가 빌드 때 사이트에 싣는 구성 요소는 다음 조건을 따른다. KaTeX JS·CSS, Popper, Tippy, elasticlunr, fuzzysort는 MIT, KaTeX 글꼴은 SIL OFL 1.1, W3C 파생 검색 코드는 W3C, unicode-input과 Verso 자체 자산은 Apache-2.0이다. 게시된 사이트에는 권리자 고지와 전문을 담은 `THIRD-PARTY-NOTICES.txt`, `OFL-1.1-KaTeX-fonts.txt`(글꼴 폴더에는 `OFL.txt`)와 「Sources and Licences」 부록의 고지가 함께 실린다. 원본은 `verso/third-party/`에 있다. 본문이 인용하는 원서와 논문은 서지 인용과 링크로만 참조하며 이 저장소에 포함하지 않는다. 장별 목록과 판본은 [「Sources and Licences」 부록](verso/DTBook/Sources.lean)이 관리한다. 각 저작권은 원저자에게 있다. 점검 근거는 [docs/licensing.ko.md](docs/licensing.ko.md)에 있다.

**기여 조건(inbound = outbound).** 기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다.

재사용할 때의 표기 예: “Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4”, https://maokami.github.io/lean4-dependent-types/, CC BY 4.0. 바꾼 내용이 있으면 함께 밝힌다.

Text is licensed under CC BY 4.0 and code under Apache-2.0; third-party material keeps its own license. By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.
