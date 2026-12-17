-- English SHA-256: fa0e839cfa0e707d24111e1b191c4e9b9e73c32aafe35ef475eab9a996654045
-- Terminology SHA-256: b17c0a8a39d0766e681d63ed5b752b49cf00717e10bbff92884329ff54adf85c
import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch10
import DTBook.Demo.Ch11Safety
import DTBook.Demo.Ch11Comparison

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "합류성과 2부 안전성" =>

%%%
tag := "ch11"
file := "chapter-11"
number := false
%%%

:::chapterGuide
*이 장에서.* 두 환원을 합치고 공통 환원 결과로 타입의 머리를 구별한다. 검사를 통과한 닫힌 항은 유한한 실행의 어느 지점에서든 값이거나 한 걸음 더 갈 수 있음을 보인다.

*먼저 읽을 곳.* [변환](chapter-04/index.html), [건전성](chapter-09/index.html), [자연수 제거](chapter-10/index.html).
:::

*Lean 4* · [DTBook.Demo.Ch11](lean/Ch11.html) · [DTBook.Demo.Ch11Safety](lean/Ch11Safety.html) · [전체 Lean 소스](lean/index.html)

타입 안에서 계산을 해도 불 응답을 함수처럼 적용할 수 없다고 어떻게 아는가? 조건식 타입은 계산하면서 바깥 생성자가 바뀔 수 있어 계산 전의 겉모양만으로는 부족하다. 먼저 한 항을 두 가지 방법으로 줄인 뒤 같은 곳에 이르게 한다. 그 성질로 값의 모양을 알아내고 실행이 어떻게 이어지는지 설명한다.

# 11.1 머리 생성자를 구별하려면
%%%
tag := "ch11-v2-s1"
number := false
%%%

5장에서 $`T(\mathsf{true})`의 응답은 변환으로 불 타입을 얻는다. $`T(\mathsf{false})`에서는 함수 타입을 얻는다. 두 타입이 변환 가능하면 불 리터럴을 함수 자리에 넣을 수 있다. 정의 4.2의 등식은 거꾸로 읽거나 이어 붙일 수도 있다. 그런 연결이 불가능함을 보이기 위해 양 끝에서 출발하는 순방향 경로가 어디서 만나는지 살핀다.

이 장 주소에서 단순 언어의 진행과 보존을 찾던 독자는 [3.4절](chapter-03/index.html#ch03-v2-s4)과 [3.5절](chapter-03/index.html#ch03-v2-s5)에서 그 내용을 읽을 수 있다.

# 11.2 순방향 환원과 실행
%%%
tag := "ch11-v2-s2"
number := false
%%%

주석 붙은 영의 후속자에 앞수 제거자를 적용하자. 변환의 후속자 등식으로는 주석 붙은 앞수를 바로 얻을 수 있다. 값 호출 실행에서 후속자 안쪽은 값이어야 한다. 그래서 첫 실행 걸음은 제거자 안쪽과 후속자 안쪽의 걸음 규칙을 차례로 써서 주석을 지운다. 두 선택을 아래에서 각각 유도한다.

```lean
namespace Dep.Ch11Text
open Check NatExamples

def delayedPred : E :=
  .natrec .nat .zero (.var 1) (.succ (.ann .zero .nat))

example : Conv delayedPred (.ann .zero .nat) := .natrecSucc

example : Step delayedPred
    (.natrec .nat .zero (.var 1) (.succ .zero)) :=
  .natrecArg (.succArg .annErase)

example : ¬ Step delayedPred (.ann .zero .nat) := by
  intro h
  cases h with
  | natrecSucc v => cases v
```

첫 등식에는 타이핑이나 값 전제가 없다. 마지막 증명은 제안한 실행 걸음을 역전한다. 가능한 뿌리 규칙은 주석 붙은 앞수가 값이기를 요구하는데, Value에는 주석 생성자가 없다.

# 11.3 병렬 환원과 치환
%%%
tag := "ch11-v2-s3"
number := false
%%%

`Par t u`를 $`t\Rightarrow u`로 쓴다. 합동 규칙은 바인더 아래를 포함해 여러 자식을 한 유도에서 줄인다. 뿌리 규칙을 쓸 때 결과에 남는 자식도 함께 줄일 수 있다. `Par.rfl`로 각 항을 그대로 둘 수도 있다. 이 관계는 타이핑을 요구하지 않는 구문 위의 관계이며 `Par.conv`가 각 병렬 걸음을 변환으로 바꾼다.

β에서 $`b\Rightarrow bprime`와 $`a\Rightarrow aprime`를 골랐다고 하자. 이 선택과 함께 바깥 적용을 줄이면 $`bprime[aprime]`에 이른다. 뿌리만 먼저 줄인 선택과 비교하려면 $`b[a]\Rightarrow bprime[aprime]`가 필요하다. `Par.sub`의 증명은 본체의 환원과 치환이 인덱스마다 주는 환원을 따라간다. 바인더 아래에서는 새 인덱스를 그대로 두고 기존 치환값의 인덱스를 올린다. 자연수의 단계식에는 이 동작을 두 번 적용한다.

```lean
example (b : Par t u) (a : Par x y) :
    Par (inst t x) (inst u y) := b.inst a

example : lift (single .zero) 1 = .zero := rfl

example : lift (lift (single .zero)) 1 = .var 1 := rfl
```

두 바인더를 둔 단계에서 인덱스 1은 앞수다. 한 번만 올리면 치환이 이 묶인 앞수 자리에 영을 넣는다. 두 번 올리면 앞수 자리가 보존된다.

# 11.4 완전 전개와 다이아몬드
%%%
tag := "ch11-v2-s4"
number := false
%%%

항등 함수를 주석 붙은 영에 적용한다. 바깥 β만 줄이면 주석 붙은 영이 남고, 인자만 줄이면 영을 인자로 둔 적용이 남는다. 첫 경로에서 주석을 지우고 둘째 경로에서 β를 적용하면 둘 다 영을 얻는다. 코드에서는 두 결과에서 출발하는 걸음을 직접 만든다.

```lean
def call : E := .app (.lam (.var 0)) (.ann .zero .nat)
def onlyArg : E := .app (.lam (.var 0)) .zero

theorem callRoot : Par call (.ann .zero .nat) :=
  .beta .var (Par.rfl _)

theorem callInside : Par call onlyArg :=
  .app (.lam .var) (.annErase .zero)

example : Par (.ann .zero .nat) .zero ∧ Par onlyArg .zero :=
  ⟨.annErase .zero, .beta .var .zero⟩

example : cd call = .zero := rfl
```

완전 전개 cd는 원래 식의 뿌리에 환원 규칙이 맞으면 그 규칙을 고르고, 규칙에 따라 자식을 전개한다. 위 겹침에서는 전개한 결과를 대입해 공통 결과를 얻는다. 일반 삼각형 정리는 한 걸음의 모든 결과가 출발 항의 cd로 병렬 환원된다고 말한다. 두 삼각형의 도착점이 같으므로 다이아몬드가 된다. 전개는 새 환원 자리를 드러내기도 한다. 가령 단계가 인덱스 0이면 후속자 뿌리를 줄인 자리에 영에 대한 재귀 호출이 남아 다시 줄일 수 있다.

```lean
example : cd (.natrec .nat .zero (.var 0) (.succ .zero)) =
    .natrec .nat .zero (.var 0) .zero := rfl

example (p : Par t u) : Par u (cd t) := p.triangle
```

# 11.5 합류성, 분리, 단사성
%%%
tag := "ch11-v2-s5"
number := false
%%%

*정리 11.1 (합류성).* 빈 경로를 포함한 유한 병렬 경로를 $`\Rightarrow^*`로 쓴다. 다이아몬드를 거듭 적용해 한 걸음을 한 경로 전체 건너편으로 옮긴다(`Par.strip`). 다른 경로에 대한 귀납으로 같은 출발점에서 나온 두 경로를 합친다. 이제 두 합류가 끝점 하나를 공유하면 그 끝점의 두 경로를 다시 합쳐 연결할 수 있다. 그래서 변환 유도는 합류를 주고, 공통 도착점에 이르는 두 순방향 경로는 변환도 준다.

```lean
example (p : ParStar t u) (q : ParStar t v) :
    ∃ w, ParStar u w ∧ ParStar v w := p.confluent q

example : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w :=
  conv_iff_join
```

*따름정리 11.2 (분리와 단사성).* 분리는 이미 드러난 타입 생성자에 적용한다. 그런 머리는 순방향 환원에서 보존된다. 불 타입과 곱 타입의 공통 도착점은 서로 다른 두 머리를 동시에 가져야 하므로 존재할 수 없다. 두 곱의 공통 도착점에서는 각 성분에 이르는 경로를 얻는다. 성분별 경로 쌍을 변환으로 읽으면 단사성이 된다. 합과 동일성 타입도 같은 방식으로 다루며 우주 층은 별도 성분 경로 없이 보존된다.

```lean
example (h : Conv .bool (.univ i)) : False := by
  cases h.separation (k := .bool) (l := .univ i) rfl rfl

example (h : Conv (.pi A B) (.pi C D)) : Conv A C ∧ Conv B D :=
  h.pi_inj
```

# 11.6 정준형과 진행
%%%
tag := "ch11-v2-s6"
number := false
%%%

*정리 11.3 (진행).* 닫힌 적형 항은 값이거나 한 걸음 실행할 수 있다. 적용에서는 함수 쪽 귀납가정을 먼저 쓴다. 함수가 값이면 인자 쪽 귀납가정을 쓴다. 둘 다 값이면 함수의 타이핑은 변환을 거쳤더라도 곱 타입을 준다. 분리에 의해 값의 원래 타입 머리도 곱이어야 한다. 정준형을 역전하면 람다이므로 β 규칙을 쓸 수 있다. 자연수 제거자도 같은 방법으로, 분기 대상이 값이 되었을 때 영 또는 값의 후속자임을 얻는다.

```lean
example (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    Canonical .pi t := h.canonical v c rfl

example (h : Has [] t A) : Value t ∨ ∃ u, Step t u :=
  progress h
```

# 11.7 의존 타입에서의 보존
%%%
tag := "ch11-v2-s7"
number := false
%%%

*정리 11.4 (보존).* 적형 문맥에서 실행 한 걸음은 원래 타입을 보존한다. β의 경우 역전으로 람다의 곱 타입을 얻고 단사성으로 적용이 쓴 곱과 대조한다. 인자를 필요한 정의역으로 변환해 몸에 대입한다. 대입 뒤에도 두 공역은 변환 가능하므로 결과는 적용의 타입을 유지한다.

`natrecArg`에서는 입력이 $`t`에서 $`u`로 바뀐다. 귀납가정으로 $`u`에 Nat을 주므로 제거자의 결과에 $`P[u]`를 줄 수 있다. 원래 타입은 $`P[t]`였다. 실행 걸음마다 변환을 얻으며(`Step.conv`), 그 대칭을 `Conv.inst_arg`로 가족 안에 옮긴다. $`t`의 원래 타이핑으로 $`P[t]`가 타입임을 확인한 뒤 Conv로 마무리한다. 뿌리의 후속자 규칙은 앞수가 값이기를 요구한다. 앞수에서의 재귀 호출은 먼저 실행하지 않고 단계의 귀납가정 변수에 그대로 대입한다. 과제 11.5에서 이 결과 항의 타입을 유도한다.

```lean
theorem recArgTyped (wf : WF Γ) (d : Step t u)
    (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero))
    (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (tT : Has Γ t .nat) :
    Has Γ (.natrec P z s u) (inst P t) :=
  .conv (.natrec p zT sT (preservation wf tT d))
    (d.conv.symm.inst_arg _) (tT.inst_type p)
```

이 Lean 예는 분기 대상의 Nat 타입을 유지하기 위해 보존 정리를 썼다. 귀납 증명 안에서는 더 작은 그 걸음에 대한 귀납가정이 이 전제를 준다. 반사성에서 수송하는 경우에는 동일성 타입의 단사성이 필요하다. 실제 반사성의 두 끝점은 같으므로, 기대한 양 끝점을 같은 가족에 넣은 타입을 변환으로 이을 수 있다.

# 11.8 검사 성공에서 실행 안전성으로
%%%
tag := "ch11-v2-s8"
number := false
%%%

*따름정리 11.5 (검사 성공 뒤의 안전성).* 먼저 9장의 건전성으로 타이핑 유도를 얻는다. 빈 적형 문맥에서 시작해 유한 실행 경로를 따라 보존을 적용한 뒤, 도달한 항에 진행을 쓴다. 빈 경로도 가능하고 어느 유한한 지점에서도 같은 결론을 얻는다. 실행 걸음 수의 상한은 가정하지 않는다.

```lean
theorem annotatedDoublePath :
    Steps (.app (.ann double (arr .nat .nat)) (num 2)) (num 4) :=
  .head (.appFun .annErase) double_two_runs

example : Value (num 4) ∨ ∃ w, Step (num 4) w :=
  infer_safe double_two_inferred annotatedDoublePath

example (h : check fuel [] t A = .ok ()) (run : Steps t u) :
    Value u ∨ ∃ w, Step u w := check_safe h run
```

적형 문맥의 자유 변수는 타입 합성에 성공해도 실행 걸음이 없을 수 있다. 그래서 공개 검사기의 안전성 정리에는 빈 문맥이 들어간다. 보존 보조정리는 임의의 적형 문맥을 받는다.

# 11.9 비교와 실행이 멈췄을 때 알 수 있는 것
%%%
tag := "ch11-v2-s9"
number := false
%%%

머리 탐색은 람다에서 멈춘다. 깊은 탐색은 람다 아래의 주석도 지울 수 있지만 실행은 몸으로 들어가지 않는다. 깊은 탐색에서 next가 none을 돌려주는 것은 구문이 정규형이라는 조건과 동치다. 변환 가능한 두 깊은 정규형의 공통 환원 결과는 각 정규형 자체일 수밖에 없다. 따라서 완료된 비교는 실제로 변환이 불가능함을 보고할 수 있다.

*정리 11.6 (비교 불일치).* compare가 불일치를 돌려주면 두 식은 변환 가능하지 않다. 소진이 아닌 응답을 얻은 경우에는 변환 불가능성에서 불일치도 따라온다. 한도 영에서 참·거짓의 응답 타입은 비교 한도를 소진한다. 한도 하나에서는 비교가 끝나고 다른 정규형이 나온다. 안쪽을 줄일 수 있는 람다와 전개 결과를 비교해도 한도 영에서는 소진될 수 있다. 구문이 같은 두 입력은 한도 영에서도 바로 같다고 답한다.

```lean
example : compare 0 (T (.lit true)) (T (.lit false)) =
    .exhausted := rfl

example : compare 1 (T (.lit true)) (T (.lit false)) =
    .mismatch := rfl

example : ¬ Conv (T (.lit true)) (T (.lit false)) :=
  compare_mismatch_correct (fuel := 1) rfl

example : compare 0 (.lam (.ann .zero .nat)) (.lam .zero) =
    .exhausted := rfl

def bareCall : E := .app (.lam (.var 0)) (.lit true)

example : Has [] bareCall .bool :=
  .app (.lam (.pi .bool .bool) (.var .here)) .lit

example (n : Nat) : infer (n + 2) [] bareCall = .mismatch := rfl
```

주석 없는 호출에는 선언적 타입이 있지만 합성은 함수 자리의 주석 없는 람다에서 시작할 수 없다. 그러므로 검사기 전체의 불일치는 타입 둘의 비교 외에도 합성 규칙의 부재에서 나올 수 있다. 비교나 검사에서 소진된 것만으로 변환이나 타이핑의 성립 여부를 정할 수 없다. 선택 과제 11.7은 reduce에 관한 더 좁은 명제를 증명한다. 한 번 성공했다면 한도를 하나 늘려도 같은 답을 얻는다. 지금까지 소진만 나온 계산에 필요한 한도를 주는 정리는 아니다.

진행과 보존은 실행이 계속 걸음을 갈 수 있게 한다. 모든 적형 항이 종료함까지 증명하지는 않는다. 특히 빈 타입의 닫힌 항이 주어진다면 값에는 이르지 못한다. 빈 타입의 닫힌 항이 아예 없음을 보이려면 더 필요하다. 이 책에서 얻은 보증은 검사 성공에서 타이핑 유도를 얻고, 닫힌 프로그램이 유한한 실행 지점에서 막히는 경우를 배제한다는 것이다.

```lean
end Dep.Ch11Text
```

이 책은 입력에 따라 타입이 달라지는 프로그램을 실행 전에 검사하는 문제에서 출발했다. 불 회로에서 시작해 모드와 응답을 묶고, 그 응답을 옮기고 세는 규칙을 만들었다. 이제 검사에 성공한 닫힌 프로그램은 유한한 실행 뒤에도 막히지 않는다고 말할 수 있다. 이 결론은 검사가 허용하는 입력의 범위와 종료 문제를 구별해 준다.

# 11.10 정의와 정리, Lean에서 찾을 곳
%%%
tag := "ch11-v2-s10"
number := false
%%%

증명 모듈에서 Par와 ParStar는 환원을, Step과 Steps는 실행을 나타낸다. 삼각형과 경로 정리에서 분리·단사성·정준형으로 이어진다. Lean에서 모양을 얻는 증명은 지표가 있는 유도를 cases로 나누며, 보존과 선택 한도 문제에서는 귀납을 쓴다. 연습과 과제 시트는 같은 생성자와 보조정리로 더 작은 유도를 만드는 문제다.

Lean 증명은 동반 모듈 [DTBook.Demo.Ch11Parallel](lean/Ch11Parallel.html), [DTBook.Demo.Ch11](lean/Ch11.html), [DTBook.Demo.Ch11Safety](lean/Ch11Safety.html), [DTBook.Demo.Ch11Comparison](lean/Ch11Comparison.html)에서 읽을 수 있다.
