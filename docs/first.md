# 1. 출고 규칙을 증명 항으로 쓰기

**시작 파일을 열기 전에** 출고 뒤 영수증을 얻는 데 필요한 마지막 규칙을 찾는다. 출고 증명을 영수증 발급 규칙에 건넨다. 이 규칙은 어느 명제의 증명을 받는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/1)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

스캔한 소포는 포장할 수 있고 포장한 소포는 출고할 수 있다. 포장 규칙과 출고 규칙, 그리고 스캔 증명이 주어졌다. 이 세 가정으로 출고 증명을 만들어 보자. 원서에서는 §0.2에서 타입을 명제로 읽고, §2.2.4에서 가정과 결론을 잇는다. §4.1.4에서 함수의 타입 규칙을 확인하고 §4.1.7에서 같은 추론을 함수로 다시 읽는다. [원서 위치](sources.md)

`Scanned`, `Packed`, `Sent`는 명제다. 종이 증빙에 비유한 것은 각 명제의 증명 항이다. `pack scan : Packed`가 성립해야 바깥의 `ship`에 인자를 건넬 수 있다.

## 손으로 먼저 한 단계

`A : Prop`은 A가 명제라는 선언이다. `a : A`는 그 명제의 증빙 하나다. `A → B`를 증명하려면 A의 증빙을 받아 B의 증빙을 돌려주는 함수를 만든다. 이미 `f : A → B`가 있다면 `f a`가 바로 B의 증빙이다.

아래 두 예제를 작업 파일 위에 붙여 실행해 보자. 첫 줄에서는 함수의 입력을 받아 그대로 돌려준다. 두 번째 예제의 `intro`는 가정에 이름을 붙이고, `exact`는 목표 타입에 맞는 항을 건넨다. Lean 커널은 전술이 조립한 증명 항도 검사한다.

```lean
example {A : Prop} : A → A := fun a => a
example {A : Prop} : A → A := by
  intro a
  exact a
```

## 독립 실습

1. 루트에서 `cp -n docs/start/FirstProof.lean Trial.lean`을 실행한다. [시작 파일](start/FirstProof.lean)의 두 이름 dispatchTerm과 dispatchSteps를 유지한다. 첫 선언에서 콜론과 `:=` 사이에 명세를 쓴다. 받는 순서는 출고 규칙, 포장 규칙, 스캔 증빙이다. 규칙 하나의 타입은 괄호로 묶는다. `A → B → C`는 `A → (B → C)`로 읽는다.
2. 결과 타입이 Sent인 호출을 고른다. 그 호출의 인자를 어떤 규칙으로 만들 수 있는지 종이에 중간 타입까지 적고, `fun`으로 시작하는 항을 완성한다.
3. 두 번째 선언에는 같은 명제를 쓰고 `by` 아래에서 `intro`, `apply`, `exact`로 푼다. `apply f`는 목표가 f의 결론일 때 필요한 입력을 새 목표로 남긴다.
4. `python3 tools/grade.py FirstProof Trial.lean`을 실행한다. 채점기는 일반 경고를 표시하며, 오류와 미완성 증명·추가 공리 의존을 실패로 처리한다. 통과 뒤 마지막 출고 규칙에 스캔 증빙을 곧장 넣어 본다. 진단의 요구 타입과 실제 타입을 기록하고 원복한다. 처음 시작 파일에서 명제를 추론할 수 없다는 오류는 직접 명세를 쓸 자리다.

**통과 기준**은 두 선언 모두 지정한 입력 순서에서 출고 증빙을 반환하고, 잘못된 적용에는 어떤 증빙이 빠졌는지 설명하는 것이다. 다음에는 증빙 두 개를 한데 묶거나 둘 중 하나를 꺼내 써야 하는 상황을 만난다. [힌트](hints/first.md) · [풀이](solutions/first.md) · [2장](cases.md)

## 확인 문제 채점과 복기

작업본 끝의 `dispatchReceipt` 정리를 완성한다. `python3 tools/grade.py FirstProof Trial.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/first.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py FirstProof`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialFirstProof.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py FirstProof .workbook/browser/TrialFirstProof.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
