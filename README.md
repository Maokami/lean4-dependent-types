# Lean 4 실습집 · 명세에서 증명까지

Lean 4에서 명세를 명제로 적고 증명하는 법에서 출발해, 작은 객체언어의 평가·바인딩·타입 규칙을 정의하고 그 메타이론을 증명한다. 마지막에는 의존 타입을 가진 작은 코어의 검사기를 만들고 그 성공 결과가 건전함을 증명한다.

교재는 영어 정본 21장과 같은 구조의 한국어판으로 이루어진다. 1부(1–6장)는 Lean의 명제와 증명, 2부(7–14장)는 불 조건식에서 System F까지 객체언어의 평가와 타입, 3부(15–20장)는 람다 큐브, 의존 곱, 변환, 우주와 양방향 검사기를 다룬다. 21장은 보충이다. [장별 내용과 원서 절](docs/curriculum.ko.md)

각 장은 앞 장에서 만든 언어나 개념이 무엇을 아직 표현하지 못하는지에서 시작한다. 본문의 Lean 정의와 정리는 모두 Verso 빌드에서 검사된다. 장 끝의 연습문제에는 펼쳐 보는 힌트와 Lean 편집기가 있고, 풀이는 ‘Solutions and Further Reading’, 정리별 출처는 ‘Sources and Formalization’에 있다. [교재 원고](verso/DTBook.lean) · [용어집](verso/DTBook/Glossary.lean) · [독자 이용 안내](docs/reader-guide.ko.md)

영어 21장을 기준으로 한국어판을 장마다 대조해 게시한다. [한국어판 읽기와 번역 절차](docs/korean-translation.ko.md) · [정정 제안](https://github.com/Maokami/lean4-dependent-types/issues/new?template=correction.md) · [직접 PR로 고치기](docs/feedback-maintenance.ko.md)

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

이 저장소는 비공개이고 GitHub Pages 게시는 저장소 변수로 꺼 두었다. PL 교재와 이 교재의 구조 대조와 이전 판단은 [대조 문서](docs/pl-alignment.ko.md)에 있다.

## 라이선스

- **글** (영어 원고와 한국어판의 산문, 용어집, 서문, `docs/`의 문서): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). 전문은 [`LICENSE-CONTENT`](LICENSE-CONTENT)에 있다.
- **코드** (원고의 모든 Lean 코드 블록, 사이트가 내보내는 Lean 시작 파일, `verso/`의 Python·Lean 실행 파일, `verso/static/`, `scripts/`, `tests/`, `.github/`의 workflow와 gh-aw 원본): [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0). 전문은 [`LICENSE`](LICENSE)에 있다.
- `.lean` 원고 파일에는 글과 코드가 함께 있다. ```` ```lean ```` 블록은 Apache-2.0이고, 그 밖의 문장은 CC BY 4.0이다.
- 제외 대상: 인용한 원서는 이 저장소에 없으며 각자의 이용 조건을 따른다. Verso가 사이트에 싣는 제3자 구성 요소(KaTeX 등)는 각자의 라이선스를 따르고, 사이트의 「Sources and Licences」 부록에 목록이 있다. 점검 근거는 [docs/licensing.ko.md](docs/licensing.ko.md)에 있다.
- **기여**: 정정 PR, 독자 질문·Discussions·Issue, 자동화가 만든 PR을 포함한 모든 기여는 같은 조건으로 받는다(글은 CC BY 4.0, 코드는 Apache-2.0). 기여를 제출하면 이 조건에 동의한 것으로 본다.
