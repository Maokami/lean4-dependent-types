# Lean 4로 읽는 The Little Typer

*Reading The Little Typer with Lean 4*  
**Pie에서 Lean으로 옮겨 배우는 의존 타입**

Daniel P. Friedman과 David Thrane Christiansen의 원서를 곁에 두고 공부하는 개인 학습용 독립 교재다. 예제와 실습은 이 교재를 위해 작성했다. 장 제목과 쪽수는 [MIT Press 공식 목차](https://mitpress.ublish.com/book/the-little-typer)에서 확인할 수 있다.

| 원서에서 읽을 곳 | Lean에서 직접 열 파일 |
| --- | --- |
| 1장 *The More Things Change, the More They Stay the Same* (2쪽), 2장 *Doin’ What Comes Naturally* (32쪽) · 식의 타입과 자연수 | [값을 예측하는 시작 파일](docs/start/Values.lean) |
| 6장 *Precisely How Many?* (128쪽), 14장 *There’s Safety in Numbers* (294쪽) · 길이에 맞는 위치 | [길이를 바꾸는 시작 파일](docs/start/Slots.lean) |

[읽기 지도와 실행 준비](docs/index.md) → [1. 값과 타입](docs/values.md) → [2. 길이와 위치](docs/slots.md)

각 단원의 시작 파일을 복사하고 예상 결과를 적은 뒤 터미널에서 실행한다. 힌트와 풀이는 단원 끝에서 따로 열 수 있다.

## 로컬 검증

Lean 4.36.0과 Python 3.12 환경에서 다음을 실행한다.

```sh
lean --version
python3 tools/check.py
python3 -m pip install -r requirements.txt
python3 -m mkdocs build --strict
python3 .github/check_template_drift.py --root . --strict
```

렌더된 첫 페이지는 site/index.html이다. 템플릿은 Maokami/textbook-template v0.3.0 (811685c426c3a4a67bc15d398c2fcdae9c91ffc4)의 release.py init과 static-pages 프로필로 생성했다. 관리 파일과 manifest를 채택하고 한국어 단원은 Markdown으로 작성했다. 빌드는 로컬에서 하며 Pages 게시나 외부 의견 접수는 구성하지 않았다.

## Continuous AI

Actions의 Textbook pilot에서 Run workflow를 선택하면 GitHub 호스트 안에서 고정 모델이 2단원 한 절을 읽고 검토 의견을 생성한다. textbook-pilot artifact의 report.json에서 기준 SHA, 원문과 모델 응답을 대조한다. 실행 성공은 추론과 저장의 성공이며 의견 채택은 사람이 실습을 재현해 결정한다. 주간 예약은 매주 월요일 01:37 UTC다. 실제 예약 실행은 Actions에서 event가 schedule인 행으로 확인한다.
