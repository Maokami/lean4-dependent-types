-- English SHA-256: edeb477fe8a04fa4065b8cc71794a7e6b7f25efd22487ffcaacc04617dc365e7
-- Terminology SHA-256: c9842718af09f69fd4e539c0650d03308a973c84acd6f9687e25eba875589403
import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch10
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "자연수와 귀납" =>
%%%
tag := "ch10"
file := "chapter-10"
number := false
%%%

:::chapterGuide
*이 장에서.* 자연수 제거자로 계산하고, 타입과 귀납 증명을 만들며, 검사기에 추가된 경우를 읽는다.

*먼저 읽을 곳.* 의존 쌍, 수송, 검사기의 건전성([6장](chapter-06/index.html), [7장](chapter-07/index.html), [9장](chapter-09/index.html)).
:::

*Lean 4* · [DTBook.Demo.Ch10](lean/Ch10.html) · [공유 언어](lean/Dep.html) · [전체 Lean 소스](lean/index.html)

판독기가 응답을 두 개 돌려줘야 하는데 호출자가 응답 한 개짜리 값을 건넸다고 하자. 실행하기 전에 빠진 응답을 찾을 수 있을까? 먼저 불 응답 두 개를 담는 타입을 만들고 개수를 자연수 인자로 바꾼다. 이 타입을 계산하는 규칙으로 귀납 증명도 만든다.

# 10.1 길이를 아는 응답열
%%%
tag := "ch10-v2-s1"
number := false
%%%

6장에서는 모드와 응답을 함께 저장했다. 여기서는 모드를 고정하고 개수를 입력으로 받는다. 불 응답이 두 개라면 쌍의 첫 성분에 첫 응답을, 둘째 성분에 남은 응답과 끝 표시를 넣는다. 응답이 세 개라면 같은 방식으로 쌍 한 층을 더 만든다.

이 장 주소에서 약화와 치환을 찾던 독자는 [2.7절](chapter-02/index.html#ch02-v2-s7)에서 그 내용을 읽을 수 있다.

# 10.2 형성과 도입
%%%
tag := "ch10-v2-s2"
number := false
%%%

*정의 10.1 (자연수).* 형성 규칙은 작은 타입을 만든다. 도입 규칙은 개수를 영에서 시작하고 후속자로 하나씩 늘린다.

$$`\dfrac{}{\Gamma\vdash\mathsf{Nat}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash 0:\mathsf{Nat}}\quad\dfrac{\Gamma\vdash k:\mathsf{Nat}}{\Gamma\vdash S k:\mathsf{Nat}}`

$`2`는 $`S(S0)`이고 $`4`는 영에 후속자를 네 번 붙인 항이다. 공유 구문에서 이 식은 트리다. `num`은 Lean 자연수를 받아 대상 언어의 식을 만든다.

```lean
open Dep Dep.NatExamples

example : Has [] (num 2) .nat := Has.succ (Has.succ Has.zero)
```

# 10.3 의존 제거와 손 계산
%%%
tag := "ch10-v2-s3"
number := false
%%%

*정의 10.2 (자연수 제거).* 자연수를 지표로 받는 가족 $`z.P`를 고른다. 영의 경우는 영에서의 결과를 주고, 후속자 단계는 앞수와 그 수에서 얻은 재귀 결과를 받아 후속자에서의 결과를 만든다.

$$`\dfrac{\Gamma,z:\mathsf{Nat}\vdash P:\mathsf U_i\quad\Gamma\vdash b:P[0/z]\quad\Gamma,k:\mathsf{Nat},r:P[k/z]\vdash s:P[S k/z]\quad\Gamma\vdash t:\mathsf{Nat}}{\Gamma\vdash\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ t:P[t/z]}`

$$`\begin{aligned}\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ 0&\equiv b\\\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ (S k)&\equiv s[k,\,\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ k]\end{aligned}`

두 번째 등식에서는 두 자리를 한꺼번에 바꾼다. 단계에서 `#1`은 앞수, `#0`은 재귀 결과다. 가족에는 새 바인더가 하나뿐이다. Lean의 `stepTy`는 단계의 두 바인더 아래에서 가족의 지표를 후속자로 바꾸고, 규칙이 적용될 때 `inst2`가 두 바인더에 인자를 넣는다.

`double`의 가족은 상수 $`\mathsf{Nat}`, 초깃값은 영, 단계는 $`S(Sr)`이다. 이 제거자를 $`t`에 적용한 식을 $`D(t)`라 하자. 먼저 β로 $`D(2)`를 얻는다. 후속자 등식을 맨 바깥에 한 번, 후속자 두 개 안에 한 번 적용한다. 마지막으로 영 등식이 가장 안쪽을 영으로 바꾼다.

$$`\mathsf{double}\ 2\equiv D(2)\equiv S(S(D(1)))\equiv S(S(S(S(D(0)))))\equiv 4`

아래 첫 증명은 변환 유도를 만든다. 둘째 증명은 같은 네 걸음을 실행 규칙으로 따른다. 후속자 규칙에서 앞수는 이미 값이고, `succArg`가 후속자 안의 걸음을 허용한다.

```lean
example : Conv (.app double (num 2)) (num 4) := double_two

example : Steps (.app double (num 2)) (num 4) := double_two_runs
```

# 10.4 길이 색인 타입의 계산
%%%
tag := "ch10-v2-s4"
number := false
%%%

초깃값을 $`\mathsf{Unit}`으로 놓고 단계마다 앞서 만든 타입 앞에 불 자리를 하나 둔다. 이번 가족은 상수 우주 $`\mathsf U_0`이다. $`\mathsf U_0:\mathsf U_1`이므로 가족을 만들 때는 층 1을 쓰고, 결과는 층 0의 타입이다. 제거자로 타입을 계산하는 이 쓰임을 *큰 제거*라 한다.

*정리 10.1 (응답 두 개).* 후속자 등식 두 번과 영 등식 한 번으로 $`\mathsf{Tuple}\ 2`는 $`\mathsf{Bool}\times(\mathsf{Bool}\times\mathsf{Unit})`가 된다. 안쪽 쌍은 불 값과 단위 값을, 바깥 쌍은 첫 불 값과 안쪽 쌍을 담는다. Σ-Intro로 두 쌍을 만든 뒤 계산한 타입 등식을 거꾸로 읽어 Conv를 적용한다.

단계 `.sigma .bool (.var 1)`에서 쌍 타입의 둘째 성분에는 바인더가 하나 더 있다. 그 안에서 재귀 결과의 번호는 `#0`에서 `#1`로 밀린다. 둘째 성분 자리에 `.var 0`을 쓰면 불 성분을 가리킨다.

```lean
example : Conv (Tuple (num 2)) tuple2 := Tuple_two

example :
    Has [] (.pair (.lit true) (.pair (.lit false) .tt))
      (Tuple (num 2)) := tuple_value
```

# 10.5 단위 타입, 빈 타입, 명제로서의 타입
%%%
tag := "ch10-v2-s5"
number := false
%%%

*정의 10.3 (단위 타입과 빈 타입).* 두 타입은 모두 $`\mathsf U_0`에 속한다. 단위 타입에는 튜플의 끝 표시인 $`\mathsf{tt}`의 도입 규칙이 있다. 빈 타입의 제거 규칙은 빈 타입의 항을 가정하면 적형인 목표를 얻을 수 있게 한다.

$$`\dfrac{}{\Gamma\vdash\mathsf{Unit}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash\mathsf{tt}:\mathsf{Unit}}\quad\dfrac{}{\Gamma\vdash\mathsf{Empty}:\mathsf U_0}\quad\dfrac{\Gamma\vdash A:\mathsf U_i\quad\Gamma\vdash e:\mathsf{Empty}}{\Gamma\vdash\mathsf{absurd}\ A\ e:A}`

*정리 10.2 (불 값의 동일성에서 빈 타입으로).* $`h:\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`를 가정하자. 조건식으로 만든 `IsTrue`는 참에서 단위 타입, 거짓에서 빈 타입을 돌려준다. Conv에서 If-True를 거꾸로 읽어 `tt`에 가족의 출발점 타입을 준다. 이 값을 `h`를 따라 수송한 뒤 If-False로 그 타입을 빈 타입으로 바꾼다. Π-Intro로 가정을 묶으면 아래 함수가 된다.

```lean
example : Has [] noConfusion
    (arr (.id .bool (.lit true) (.lit false)) .empty) :=
  noConfusion_typed
```

# 10.6 대상 언어 안의 귀납 증명
%%%
tag := "ch10-v2-s6"
number := false
%%%

`plus m n`은 둘째 인자에 대해 재귀한다. 영에서 `m`, 후속자에서 재귀 결과의 후속자를 돌려준다. 그래서 자유 변수 $`n`에 대해서도 $`n+0\equiv n`이다. $`0+n`에서는 재귀할 자리가 변수여서 머리에서 두 계산 등식 중 어느 것도 적용되지 않는다. 그래도 동일성의 증명은 만들 수 있다.

*정리 10.3 (왼쪽의 영).* 가족을 $`P(z)=\mathrm{Id}_{\mathsf{Nat}}(0+z,z)`로 둔다. 영의 경우 영 등식으로 $`\mathsf{refl}\ 0`의 타입을 필요한 타입으로 바꾼다. 후속자 단계에서 $`ih:P(k)`라 하자. 수송 가족은 $`w.\mathrm{Id}_{\mathsf{Nat}}(S(0+k),S w)`다. 출발점에는 $`S(0+k)`에서의 반사성을 넣는다. 도착점은 $`\mathrm{Id}_{\mathsf{Nat}}(S(0+k),S k)`이고, 덧셈의 후속자 등식으로 이 타입을 $`P(S k)`로 바꾼다. 람다 아래에서 이 제거자를 적용한다.

단계의 수송은 `apSucc`가 만든다. 단계에서 `#1`인 앞수는 수송 가족의 새 바인더 아래서 `#2`가 된다. 수송에 넘길 증거는 단계 안에서 여전히 `#0`인 귀납가정이다.

```lean
example : zstep = apSucc (plus .zero (.var 1)) (.var 0) :=
  rfl

example : Has [] zeroPlus (.pi .nat motive) :=
  zeroPlus_typed
```

# 10.7 검사기에 추가된 경우
%%%
tag := "ch10-v2-s7"
number := false
%%%

제거자의 합성은 입력을 Nat에서 검사한다. Nat 가정을 하나 더 둔 곳에서 가족의 우주를 합성한 뒤, 영 인스턴스에서 초깃값을 검사하고 두 바인더 아래의 `stepTy`에서 단계를 검사한다. 반환 타입은 `inst P n`이다. 빈 타입 제거는 목표 타입을 분류하고 증거를 Empty에서 검사한다. 변환 절차는 영이나 후속자를 드러내 타입 안에서도 해당 등식을 쓸 수 있다.

*정리 10.4 (확장한 검사기의 건전성).* [9장](chapter-09/index.html#ch09-v2-s7)의 건전성 함의는 그대로 성립한다. 한도에 대한 귀납가정으로 제거자의 성공한 각 전제에서 유도를 얻고 `Has.natrec`으로 네 유도를 합친다. 귀납 증명 검사에 성공하면 건전성으로 문맥, 목표 타입의 우주, 타이핑 유도를 얻는다.

```lean
example :
    WF [] ∧ (∃ i, Has [] (.pi .nat motive) (.univ i)) ∧
      Has [] zeroPlus (.pi .nat motive) :=
  Dep.Check.check_sound zeroPlus_checked
```

# 10.8 Lean의 재귀와 귀납
%%%
tag := "ch10-v2-s8"
number := false
%%%

Lean에서는 가족을 Nat에서 정렬로 가는 함수로 쓴다. `Nat.rec`의 단계 함수는 앞수, 재귀 결과 순서로 이름 붙은 두 인자를 받는다. 대상 언어 트리에서는 마지막에 묶인 변수가 가장 최근 변수다. Lean의 `induction`도 영과 후속자 경우를 드러낸다. Lean의 덧셈도 둘째 인자에서 계산한다.

```lean
example :
    @Nat.rec (fun _ => Nat) 0 (fun _ ih => ih + 2) 2 = 4 :=
  rfl

example (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
```

# 10.9 지표와 한도를 확인하기
%%%
tag := "ch10-v2-s9"
number := false
%%%

자연수와 바깥 불 변수가 있는 문맥을 보자. 가족은 불 변수로 동일성의 끝점을 고를 수 있다. 단계 타입을 만들 때 가족의 `#2`이던 불 변수는 단계의 `#3`이 된다. 동일성의 지표는 `#1`의 후속자가 된다. 그 후속자 자리에 귀납 증명 `#0`을 쓰면 검사가 실패한다.

```lean
open Dep.OpenNatExample in
example : stepTy P = I (.var 3) (.succ (.var 1)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 1) =
    .ok (I (.var 1) (.var 0)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 0) = .mismatch := rfl
```

같은 `zeroPlus` 입력은 한도 16에서 소진되고 17에서 성공한다. 앞수와 증거를 바꾼 항은 한도 17에서 불일치한다. 동반 모듈의 세 등식은 이 입력들에서 직접 계산한 결과다. 소진은 결과를 미정으로 남기며, 불일치는 이 절차에서 검사가 실패했음을 기록한다.

```lean
example : Dep.Check.check 16 [] zeroPlus (.pi .nat motive) =
    .exhausted := zeroPlus_exhausted

example : Dep.Check.check 17 [] zeroPlus (.pi .nat motive) =
    .ok () := zeroPlus_checked

#check swappedStep_rejected
```

[11장](chapter-11/index.html#ch11-v2-s5)은 합류성을 증명해 의존 언어의 진행과 보존을 얻는다. 여기서는 구체적인 실행과 타이핑을 유도하고 성공한 검사에 건전성 함의를 적용했다.

# 10.10 정의와 정리, 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch10-v2-s10"
number := false
%%%

정의 10.1–10.3은 새 타이핑 규칙과 계산 규칙을 설명한다. 정리 10.1–10.3에서는 두 응답의 튜플, 빈 타입으로 가는 함수, 귀납 증명을 만들었다. 정리 10.4는 검사가 성공했을 때 타이핑 유도를 얻는 방법을 설명한다.

Lean의 `Nat.rec`에는 가족, 초깃값, 단계 함수를 넘긴다. 단계 함수는 앞수를 먼저 받고 귀납가정을 나중에 받는다. 아래 연습·과제·해답 시트는 이 장과 같은 대상 언어 구문과 검사기를 쓴다.
