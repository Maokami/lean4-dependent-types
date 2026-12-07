-- English SHA-256: 045cbd34cb983d51718aeafdb602cf1418b3d145bbeda9d03581472cffc4fba4
-- Terminology SHA-256: 898ae25781c1329350822b33637e3124bc4d8b50684b8298edbd53dca8080994
import DTBook.Disclosure
import DTBook.Translations.Ch18
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "양방향 타입 검사기" =>
%%%
tag := "ch19"
file := "chapter-19"
%%%

16–18장에서는 코어 언어의 판단 $`\Gamma\vdash t:A`를 귀납 관계로 정의하고 특정 유도에 관한 사실을 증명했다. 그러나 주어진 $`\Gamma`, $`t`, $`A`에 대해 유도가 있는지 판정하는 절차는 주지 않았다. [12장](chapter-12/index.html)에서는 단순 타입 언어에 대해 그런 절차, 곧 항의 타입을 계산하는 함수 `infer`를 쓰고 그것이 타입 관계와 일치함을 증명했다. 의존 코어의 두 특징 때문에 그 방법을 그대로 가져올 수 없다.

첫째, 추상화 $`\lambda.\,b`에는 타입 주석이 없다. 항 $`\lambda.\,\#0`은 타입 $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0`도 갖고 $`\Pi\,\mathsf{U}_1.\,\mathsf{U}_1`도 가지며, 항만 보아서는 어느 쪽인지 알 수 없다. 정의역은 바깥에서, 곧 그 항이 놓인 자리가 기대하는 타입에서 와야 한다. 둘째, 규칙 `conv`는 유도의 어디에나 적용될 수 있으므로, 규칙만으로는 어디서 타입을 비교해야 하는지, 비교에 계산이 얼마나 필요한지 정해지지 않는다. 우리는 타입이 있는 항에서 축약이 끝난다는 것을 증명하지 않았으므로, 타입을 축약하는 검사기에는 명시적인 상한이 필요하다.

*양방향 타입 검사*(bidirectional type checking)는 판단을 두 모드로 나누어 첫째 문제를 해결한다. *합성*(synthesis) $`\Gamma\vdash t\Rightarrow A`에서 타입은 항에서 계산해 내는 출력이다. 변수, 우주, 이름, 곱, 적용은 합성한다. *검사*(checking) $`\Gamma\vdash t\Leftarrow A`에서 타입은 입력이다. 추상화는 검사하고, 다른 항은 타입을 합성한 뒤 기대 타입과 비교해 검사한다. 둘째 문제는 두 상한으로 해결한다. 두 모드가 서로를 부를 수 있는 횟수를 제한하는 *깊이*(depth)와 머리 축약 하나하나를 제한하는 *연료*(fuel)다. 검사기의 성공 응답에는 언제나 $`\Gamma\vdash t:A`의 유도가 들어 있으므로, 성공은 구성상 정당화된다.

이 장을 마치면 연료를 쓰는 머리 축약, 타입 비교, 검사기의 적용 경우와 추상화 경우를 구현할 수 있다. 그리고 타입이 $`c_0`인 변수가 연료 1로는 $`\mathsf{U}_0`에서 받아들여지고 연료 0으로는 연료가 소진됨을, 의존 함수의 적용이 인스턴스화된 공역을 타입으로 받음을 계산으로 확인한다.

# 응답과 상한이 있는 머리 축약
%%%
tag := "ch19-s1"
%%%

*정의 19.1 (응답).* 검사기를 한 번 실행하면 값과 함께 성공하거나 두 이유 가운데 하나로 실패한다. 이유 `mismatch`는 적용의 함수 자리에 곱이 아닌 것이 오는 것처럼 검사기가 받아들이지 않는 꼴을 만났다는 뜻이다. 이유 `exhausted`는 깊이나 연료가 바닥났다는 뜻이다.

```lean
namespace Core

inductive Failure where
  | mismatch
  | exhausted
  deriving DecidableEq, Repr

abbrev Result := Except Failure
```

*정의 19.2 (머리 한 걸음).* `headStep t`는 $`t`에서 나가는 약한 머리 축약 걸음을 찾는다. 찾으면 다음 식을 그 걸음의 유도와 함께 돌려주고, 못 찾으면 `none`을 돌려준다. 정의 17.1의 세 규칙을 따른다. $`c_0`에서는 δ, 적용된 추상화에서는 β, 그 밖의 적용에서는 함수 자리에 `fn`이다.

```lean
def headStep (t : E) : Option {u // Red t u} :=
  match t with
  | .name 0 => some ⟨_, .delta⟩
  | .app (.lam b) a => some ⟨instantiate b a, .beta⟩
  | .app f a => (headStep f).map fun ⟨g, s⟩ => ⟨.app g a, .fn s⟩
  | _ => none
```

결과 타입 `{u // Red t u}`는 부분 타입이다. 각 값은 식 $`u`와 $`t\to u`의 증명을 묶은 것이다. 이 함수는 규칙이 정당화하지 않는 걸음을 돌려줄 수 없다.

*정의 19.3 (연료를 쓰는 머리 축약).* `head fuel t`는 걸음을 찾지 못하거나 연료를 다 쓸 때까지 `headStep`을 되풀이한다. 마지막 식 $`u`를 경로 $`t\to^* u`와 함께 돌려준다. 걸음을 찾지 못하면 연료가 $`0`이어도 $`t`를 빈 경로와 함께 돌려준다. 걸음이 있는데 연료가 $`0`이면 `exhausted`로 실패한다. `head` 작성은 연습문제 19.1이다.

*정의 19.4 (타입 비교).* `compareHeads fuel a b`는 다음과 같이 제한된 방식으로 합류를 판정한다. $`a`와 $`b`가 같은 구문 트리이면 $`b`에서 합류한다. 아니면 주어진 연료로 $`a`와 $`b`의 머리를 계산하고, 두 머리가 같은 구문 트리이면 합류를 돌려주며, 다르면 `mismatch`로 실패한다. 추상화나 곱의 안쪽은 결코 축약하지 않는다. `compareHeads` 작성은 연습문제 19.2이다.

# 합성과 검사
%%%
tag := "ch19-s2"
%%%

검사기의 성공 응답은 부분 타입이어서 각 응답이 자신의 유도를 담는다.

*정의 19.5 (증명이 딸린 응답).* $`\Gamma`에서 $`t`의 합성된 타입은 $`\Gamma\vdash t:A`의 유도가 딸린 타입 $`A`이다. $`A`의 분류는 $`\Gamma\vdash A:\mathsf{U}_i`의 유도가 딸린 레벨 $`i`이다.

```lean
abbrev Synth (Γ : List E) (t : E) := {A // Has Path Γ t A}
abbrev Classifies (Γ : List E) (A : E) := {i // Has Path Γ A (.univ i)}
```

*정의 19.6 (검사기).* 세 함수가 서로를 부른다. 각 함수는 깊이 $`d`와 연료 $`k`를 받는다. 한 함수에서 다른 함수를 부를 때마다 깊이가 하나 줄고, 깊이 $`0`에서는 응답이 `exhausted`이다.

* `synth d k Γ t`는 타입을 합성한다. 변수는 $`\Gamma`에서 조회하고, $`\mathsf{U}_i`는 $`\mathsf{U}_{i+1}`을, $`c_0`은 $`\mathsf{U}_1`을 받는다. 등록되지 않은 이름과 추상화는 `mismatch`이다. 곱 $`\Pi\,A.\,B`는 $`\Gamma`에서 $`A`를, $`A::\Gamma`에서 $`B`를 분류한 뒤 더 큰 우주를 받는다.
* `checks d k Γ t A`는 $`t`를 $`A`에 대해 검사한다. 추상화는 아래의 별도 규칙으로 다룬다. 다른 항은 타입을 합성한 뒤 `compareHeads`로 $`A`와 비교한다.
* `classify d k Γ A`는 $`A`의 타입을 합성하고 `head`로 우주까지 축약한다.

두 모드 사이에서 정보를 옮기는 두 경우는 다음과 같다.

$$`\dfrac{\Gamma\vdash f\Rightarrow F\qquad F\to^*\Pi\,A.\,B\qquad\Gamma\vdash a\Leftarrow A}{\Gamma\vdash f\,a\Rightarrow B[a]}\qquad\dfrac{C\to^*\Pi\,D.\,B\qquad\Gamma\vdash D\Rightarrow E\qquad E\to^*\mathsf{U}_i\qquad D::\Gamma\vdash b\Leftarrow B}{\Gamma\vdash\lambda.\,b\Leftarrow C}`

적용 규칙에서는 함수의 타입을 합성해 곱으로 축약하고, 그 정의역을 인자의 기대 타입으로 삼는다. 결과는 규칙 `app`에서처럼 공역을 인자로 인스턴스화한 것이다. 추상화 규칙에서는 기대 타입이 항에 없는 정의역을 공급한다. 정의역 $`D`도 타입이어야 하므로, `classify`처럼 그 합성 타입 $`E`를 우주로 축약한다. 문맥 $`[c_0]`에서 정의역 $`\#0`의 합성 타입은 $`c_0`이고 δ-걸음 하나로 $`\mathsf{U}_0`이 되므로, $`\lambda.\,\#0`은 $`\Pi\,\#0.\,\#1`에 대해 검사를 통과한다. 전제를 $`\Gamma\vdash D\Rightarrow\mathsf{U}_i`로 직접 요구하면 이 경우를 거부하게 된다. $`X\to^*Y` 꼴의 전제는 모두 `head`로 계산하며, 그 결과 경로를 `conv`에 써서 유도를 만든다. 이 두 경우의 작성은 연습문제 19.3과 19.4이다.

*정의 19.7 (문맥 검사와 공개 인터페이스).* `context d k Γ`는 가장 오래된 가정부터 $`\Gamma`의 각 가정을 분류하고, $`\Gamma`가 적형이라는 증명을 돌려준다. `inferCore d k Γ t`는 문맥을 검사한 뒤 $`t`의 타입을 합성한다. `checkCore d k Γ t A`는 문맥을 검사하고 $`A`를 분류한 뒤 $`t`를 $`A`에 대해 검사한다. 두 공개 함수는 `Result E`와 `Result Unit`만 돌려준다. 안쪽 함수가 계산한 유도는 버린다. [20장](chapter-20/index.html)에서는 공개 함수가 성공해도 여전히 유도가 있음을 증명한다.

정의 19.6과 19.7의 코드는 연습문제 19.1과 19.2에 의존하므로 연습문제의 시작 코드에 넣고, 완성된 형태는 해답에 싣는다.

# 응답의 뜻
%%%
tag := "ch19-s3"
%%%

*예 19.1 (의존 적용).* 문맥에 가정 $`f:\Pi X{:}\mathsf{U}_1.\,X` 하나가 있다고 하자. 이를 $`\Pi\,\mathsf{U}_1.\,\#0`으로 쓴다. $`f\,\mathsf{U}_0`의 타입을 합성하려고 검사기는 $`f`를 조회하고, 그 타입이 이미 곱임을 확인한 뒤 인자 $`\mathsf{U}_0`을 정의역 $`\mathsf{U}_1`에 대해 검사한다. 합성으로 $`\mathsf{U}_0\Rightarrow\mathsf{U}_1`을 얻고 비교는 바로 성공한다. 결과는 공역 $`\#0`을 $`\mathsf{U}_0`으로 인스턴스화한 것, 곧 $`\mathsf{U}_0`이다. 공역의 인덱스 $`\#0`은 변수 $`f`가 아니라 $`\Pi`가 바인딩한 매개변수다. 유도는 가정이 있는 문맥에서 만들어지며, 검사기에는 $`f`의 닫힌 항이 필요하지 않다.

*예 19.2 (한 항, 두 모드).* $`\lambda.\,\#0`의 합성은 추상화에 주석이 없으므로 `mismatch`로 실패한다. 같은 항을 $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0`에 대해 검사하면 성공한다. 검사기는 문맥에 $`\mathsf{U}_0`을 더하고 몸 $`\#0`을 $`\mathsf{U}_0`에 대해 검사한다. 따라서 합성에서 나온 `mismatch`는 그 항에 타입이 없다는 증거가 아니다.

*예 19.3 (연료).* 문맥 $`[c_0]`에서 변수 $`\#0`의 타입은 $`c_0`이다. 이것을 $`\mathsf{U}_0`에 대해 검사하려면 `compareHeads`가 $`c_0`을 δ 한 걸음으로 축약해야 한다. 깊이가 같아도 연료가 $`1`이면 검사가 성공하고 $`0`이면 `exhausted`로 실패한다. 연습문제 19.5에서 두 응답을 확인한다.

이 예들이 세 응답의 뜻을 정한다. 성공에는 유도가 딸려 온다. `exhausted`는 두 상한 가운데 하나가 너무 작았다는 것만 말한다. `mismatch`는 제한된 변환 검사를 쓰는 이 절차가 자신이 찾아본 길에서 유도를 찾지 못했다는 뜻이다. 어느 실패도 판단을 유도할 수 없다는 증명이 아니며, 언제나 충분히 큰 깊이와 연료를 계산해 주는 정리는 이 과정에 없다.

# 연습문제
%%%
tag := "ch19-s4"
number := false
%%%

연습문제는 아래 Lean 편집기에서 풀거나 이 장의 코드를 로컬에 복사해 푼다. 이 장의 연습문제는 모두 여기 전체를 실은 시작 코드 하나의 빈칸을 채운다. 시작 코드에는 `head`와 `compareHeads`(연습문제 19.1–19.2), 빈칸이 둘 있는 정의 19.6의 검사기(연습문제 19.3–19.4), 이미 완성된 정의 19.7의 문맥 검사와 공개 인터페이스, 그리고 연습문제 19.5–19.7의 진술이 들어 있다. `sorry`마다 완성할 부분이 하나씩 있다.

```lean -keep
def head (fuel : Nat) (t : E) : Result {u // Path t u} := by
  sorry

def compareHeads (fuel : Nat) (a b : E) : Result (PLift (Join Path a b)) := by
  sorry

mutual
  def synth : (depth fuel : Nat) → (Γ : List E) → (t : E) → Result (Synth Γ t)
    | 0, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t =>
      match t with
      | .var i =>
        match h : lookup Γ i with
        | some A => .ok ⟨A, .var h⟩
        | none => .error .mismatch
      | .univ i => .ok ⟨.univ (i+1), .sort⟩
      | .name 0 => .ok ⟨.univ 1, .alias⟩
      | .name (_+1) | .lam _ => .error .mismatch
      | .pi A B => do
        let ⟨i,ha⟩ ← classify d fuel Γ A
        let ⟨j,hb⟩ ← classify d fuel (A :: Γ) B
        return ⟨.univ (max i j), .pi ha hb⟩
      | .app f a => by
        sorry

  def checks : (depth fuel : Nat) → (Γ : List E) → (t A : E) → Result (PLift (Has Path Γ t A))
    | 0, _, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t, A =>
      match t with
      | .lam b => by
        sorry
      | other => do
        let ⟨B,h⟩ ← synth d fuel Γ other
        let eq ← compareHeads fuel B A
        return ⟨.conv h eq.down⟩

  def classify : (depth fuel : Nat) → (Γ : List E) → (t : E) → Result (Classifies Γ t)
    | 0, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t => do
      let ⟨A,h⟩ ← synth d fuel Γ t
      let ⟨u,p⟩ ← head fuel A
      match eq : u with
      | .univ i => return ⟨i,.conv h ⟨_,eq ▸ p,.refl⟩⟩
      | _ => throw .mismatch
end

def context (depth fuel : Nat) : (Γ : List E) → Result (PLift (WF Path Γ))
  | [] => .ok ⟨.nil⟩
  | A :: Γ => do
    let w ← context depth fuel Γ
    let ⟨_,h⟩ ← classify depth fuel Γ A
    return ⟨.cons w.down h⟩

def inferCore (d k : Nat) (Γ : List E) (t : E) : Result E := do
  let _ ← context d k Γ
  let ans ← synth d k Γ t
  return ans.val

def checkCore (d k : Nat) (Γ : List E) (t A : E) : Result Unit := do
  let _ ← context d k Γ
  let _ ← classify d k Γ A
  let _ ← checks d k Γ t A
  return ()

theorem aliasAccepted : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := by
  sorry

theorem aliasExhausted : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := by
  sorry

theorem piResult : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) =
    .ok (.univ 0) := by
  sorry

theorem fuelBoundary : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted := by
  sorry
```

*19.1.* 정의 19.3대로 `head`를 구현하라. 연료에 대해 재귀하며, 응답에는 $`t`에서 돌려준 식까지의 경로가 들어 있어야 한다.

:::disclosure
힌트

`headStep t`가 `none`을 돌려주면 연료와 상관없이 $`t`를 `Path.refl`과 함께 돌려준다. 걸음을 돌려주는데 연료가 $`0`이면 `exhausted`로 실패한다. 그 밖에는 다음 식을 연료 하나 적게 축약하고 그 걸음을 경로 앞에 붙인다.
:::

:::disclosure
힌트 2

`headStep t`가 $`u`와 `s : Red t u`를 돌려주고, $`u`에서의 재귀 호출이 $`v`와 `p : Path u v`로 성공하면, 두 증거는 가운데 식 $`u`를 공유하므로 `Path.cons s p`가 $`t`에서 $`v`로 가는 경로다.
:::

*19.2.* 정의 19.4대로 `compareHeads`를 구현하라.

:::disclosure
힌트

먼저 `if eq : a = b then …`로 구문적 등식을 검사한다. 그러면 등식의 증명을 합류를 만드는 데 쓸 수 있다. 아니면 두 머리를 계산해 같은 방식으로 비교한다. 추상화의 몸이나 곱의 안쪽을 축약하는 규칙은 더하지 않는다.
:::

*19.3.* `synth`의 적용 경우를 완성하라. 함수의 타입을 합성해 곱으로 축약하고, 인자를 정의역에 대해 검사한 뒤, 성공하면 공역을 인자로 인스턴스화해 돌려준다.

:::disclosure
힌트

함수 타입의 머리에 `match eq : form with`를 쓴다. 등식 `eq`가 있으면 `eq ▸ p`로 함수 타입에서 곱으로 가는 경로를 옮기고, 함수의 유도에 `conv`를 적용할 수 있다.
:::

:::disclosure
힌트 2

`PLift.down`은 `checks`의 성공 응답에서 유도를 꺼낸다. 유도에 쓸 `Has`의 생성자는 오류 처리와 따로 고른다. `do` 표기가 실패를 전파하므로, 유도는 성공하는 경로에서만 만들면 된다.
:::

*19.4.* `checks`의 추상화 경우를 완성하라. 기대 타입을 곱으로 축약하고, 그 정의역을 분류하고, 확장된 문맥에서 몸을 공역에 대해 검사한다.

:::disclosure
힌트

유도는 정의역의 분류와 몸의 유도에 `lam`을 적용하고, 기대 타입에서 곱으로 가는 경로로 `conv`를 적용한 것이다. 여기서는 경로가 기대 타입에서 출발하므로 합류의 오른쪽 성분이 된다.
:::

*19.5.* `aliasAccepted`와 `aliasExhausted`를 비교하라. 문맥, 항, 기대 타입, 깊이는 같고 연료만 다르다. 두 응답을 설명한 뒤 증명하라.

:::disclosure
힌트

문맥 $`[c_0]`에서 변수 $`\#0`의 타입은 $`c_0`이다. 이것을 기대 타입 $`\mathsf{U}_0`과 비교하려면 δ 한 걸음이 필요하다. 검사기를 완성하면 두 진술 모두 `rfl`로 성립한다.
:::

*19.6.* `piResult`로 예 19.1을 확인하라.

:::disclosure
힌트

증명은 `rfl`이다. 실행하기 전에 예 19.1처럼 손으로 답을 계산하라.
:::

*19.7.* 연료가 $`0`일 때 $`\mathsf{U}_1`에 대한 `head`와 $`c_0`에 대한 `head`는 같은 응답을 주는가? 예측한 뒤 `fuelBoundary`를 증명하라.

:::disclosure
힌트

우주에서는 머리 걸음이 나가지 않고, 이름에서는 하나가 나간다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch19-s5"
number := false
%%%

*19.1.* 재귀는 연료에 대해 한다. 걸음이 없는 기저 경우는 연료를 살펴보기 전에 빈 경로를 돌려준다.

```lean
def head (fuel : Nat) (t : E) : Result {u // Path t u} :=
  match headStep t with
  | none => .ok ⟨t, .refl⟩
  | some ⟨u,s⟩ =>
    match fuel with
    | 0 => .error .exhausted
    | k+1 => do
      let ⟨v,p⟩ ← head k u
      pure ⟨v, .cons s p⟩
```

*19.2.* 첫 검사에는 축약이 전혀 필요 없다. 둘째에서는 같은 연료로 두 머리를 계산한다.

```lean
def compareHeads (fuel : Nat) (a b : E) : Result (PLift (Join Path a b)) := do
  if eq : a = b then
    return ⟨⟨b, eq ▸ Path.refl, .refl⟩⟩
  let ⟨x,hx⟩ ← head fuel a
  let ⟨y,hy⟩ ← head fuel b
  if eq : x = y then return ⟨⟨y, eq ▸ hx, hy⟩⟩
  throw .mismatch
```

*19.3과 19.4.* 적용 경우의 유도는, 곱 타입으로 변환한 함수의 유도와 인자의 유도에 `app`을 적용한 것이다. 예 19.1의 $`f\,\mathsf{U}_0`에서 공역 $`\#0`은 $`f`를 가리키지 않는다. 곱의 매개변수이므로 `instantiate`의 인덱스 $`0` 가지에서 $`\mathsf{U}_0`으로 바뀐다. 추상화 경우에서는 거꾸로, 받은 곱의 공역이 몸의 기대 타입이 된다.

```lean
mutual
  def synth : (depth fuel : Nat) → (Γ : List E) → (t : E) → Result (Synth Γ t)
    | 0, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t =>
      match t with
      | .var i =>
        match h : lookup Γ i with
        | some A => .ok ⟨A, .var h⟩
        | none => .error .mismatch
      | .univ i => .ok ⟨.univ (i+1), .sort⟩
      | .name 0 => .ok ⟨.univ 1, .alias⟩
      | .name (_+1) | .lam _ => .error .mismatch
      | .pi A B => do
        let ⟨i,ha⟩ ← classify d fuel Γ A
        let ⟨j,hb⟩ ← classify d fuel (A :: Γ) B
        return ⟨.univ (max i j), .pi ha hb⟩
      | .app f a => do
        let ⟨F,hf⟩ ← synth d fuel Γ f
        let ⟨form,p⟩ ← head fuel F
        match eq : form with
        | .pi A B =>
          let ha ← checks d fuel Γ a A
          return ⟨instantiate B a, .app (.conv hf ⟨_,eq ▸ p,.refl⟩) ha.down⟩
        | _ => throw .mismatch

  def checks : (depth fuel : Nat) → (Γ : List E) → (t A : E) → Result (PLift (Has Path Γ t A))
    | 0, _, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t, A =>
      match t with
      | .lam b => do
        let ⟨form,p⟩ ← head fuel A
        match eq : form with
        | .pi D B =>
          let ⟨_,hd⟩ ← classify d fuel Γ D
          let hb ← checks d fuel (D::Γ) b B
          return ⟨.conv (.lam hd hb.down) ⟨_,.refl,eq ▸ p⟩⟩
        | _ => throw .mismatch
      | other => do
        let ⟨B,h⟩ ← synth d fuel Γ other
        let eq ← compareHeads fuel B A
        return ⟨.conv h eq.down⟩

  def classify : (depth fuel : Nat) → (Γ : List E) → (t : E) → Result (Classifies Γ t)
    | 0, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t => do
      let ⟨A,h⟩ ← synth d fuel Γ t
      let ⟨u,p⟩ ← head fuel A
      match eq : u with
      | .univ i => return ⟨i,.conv h ⟨_,eq ▸ p,.refl⟩⟩
      | _ => throw .mismatch
end
```

문맥 검사와 공개 인터페이스는 시작 코드와 같다.

```lean
def context (depth fuel : Nat) : (Γ : List E) → Result (PLift (WF Path Γ))
  | [] => .ok ⟨.nil⟩
  | A :: Γ => do
    let w ← context depth fuel Γ
    let ⟨_,h⟩ ← classify depth fuel Γ A
    return ⟨.cons w.down h⟩

def inferCore (d k : Nat) (Γ : List E) (t : E) : Result E := do
  let _ ← context d k Γ
  let ans ← synth d k Γ t
  return ans.val

def checkCore (d k : Nat) (Γ : List E) (t A : E) : Result Unit := do
  let _ ← context d k Γ
  let _ ← classify d k Γ A
  let _ ← checks d k Γ t A
  return ()
```

*19.5.* 어느 연료로든 문맥 $`[c_0]`은 적형이고 $`\mathsf{U}_0`은 분류된다. 합성으로 $`\#0\Rightarrow c_0`을 얻는다. $`c_0`과 $`\mathsf{U}_0`의 비교에는 δ 한 걸음이 필요하다. 연료가 $`1`이면 성공하고, $`0`이면 `head`가 `exhausted`로 실패한다. 변형으로 깊이를 $`0`으로 두면 δ 걸음이 필요 없는 $`\mathsf{U}_0`의 합성마저 `exhausted`이다.

```lean
theorem aliasAccepted : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := rfl

theorem aliasExhausted : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := rfl
```

*19.6.* 예 19.1의 계산이다.

```lean
theorem piResult : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) =
    .ok (.univ 0) := rfl
```

*19.7.* 같지 않다. `headStep`이 걸음을 찾지 못하면 `head`는 빈 경로를 돌려주므로, 연료가 $`0`이어도 $`\mathsf{U}_1`은 그대로 돌아온다. 이름 $`c_0`에는 δ 걸음이 필요하므로 같은 연료로는 응답이 `exhausted`이다.

```lean
theorem fuelBoundary : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted :=
  ⟨rfl, rfl⟩
```

*이 장의 공개 진술.* 다음 검사는 검사기의 인터페이스와 §19.3 예들에 대한 응답을 고정한다. 20장에서 이를 사용한다.

```lean
example (k : Nat) (t : E) : Result {u // Path t u} := head k t
example (k : Nat) (a b : E) : Result (PLift (Join Path a b)) := compareHeads k a b
example (d k : Nat) (Γ : List E) : Result (PLift (WF Path Γ)) := context d k Γ
example (Γ : List E) (t : E) : Synth Γ t = {A // Has Path Γ t A} := rfl
example (Γ : List E) (A : E) : Classifies Γ A = {i // Has Path Γ A (.univ i)} := rfl
example (d k : Nat) (Γ : List E) (t : E) : Result (Synth Γ t) := synth d k Γ t
example (d k : Nat) (Γ : List E) (t A : E) : Result (PLift (Has Path Γ t A)) := checks d k Γ t A
example (d k : Nat) (Γ : List E) (A : E) : Result (Classifies Γ A) := classify d k Γ A
example (d k : Nat) : context d k [] = .ok ⟨.nil⟩ := rfl
example (d k : Nat) (Γ : List E) (A : E) : context d k (A :: Γ) = (do
    let wf ← context d k Γ
    let ⟨_, h⟩ ← classify d k Γ A
    pure ⟨.cons wf.down h⟩) := rfl
example (i : Nat) : head 0 (.univ i) = .ok ⟨.univ i, .refl⟩ := rfl
example : head 0 (.name 0) = .error .exhausted := rfl
example (d k : Nat) (Γ : List E) (t : E) : inferCore d k Γ t = (do
    let _ ← context d k Γ
    let ans ← synth d k Γ t
    pure ans.val) := rfl
example (d k : Nat) (Γ : List E) (t A : E) : checkCore d k Γ t A = (do
    let _ ← context d k Γ
    let _ ← classify d k Γ A
    let _ ← checks d k Γ t A
    pure ()) := rfl
example (i k : Nat) : inferCore 4 k [] (.univ i) = .ok (.univ (i+1)) := rfl
example (k : Nat) (t : E) : inferCore 0 k [] t = .error .exhausted := rfl
example : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rfl
example : checkCore 16 2 [.var 0] (.univ 0) (.univ 1) = .error .mismatch := rfl
example : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 5)) = .error .mismatch := rfl
example : checks 16 2 [] (.lam (.var 0)) (.pi (.var 0) (.var 0)) = .error .mismatch := rfl
example : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := aliasAccepted
example : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := aliasExhausted
example : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) = .ok (.univ 0) := piResult
example : checkCore 16 2 [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) = .ok () := rfl
-- The domain #0 synthesizes c₀, which classify reduces to U₀ (the abstraction rule's premise).
example : checkCore 16 2 [.name 0] (.lam (.var 0)) (.pi (.var 0) (.var 1)) = .ok () := rfl
example : inferCore 16 2 [] (.lam (.var 0)) = .error .mismatch := rfl

end Core
```

마지막 두 검사가 예 19.2이다. 인자가 $`\mathsf{U}_5`인 검사는 $`\mathsf{U}_5:\mathsf{U}_6`이 정의역 $`\mathsf{U}_1`과 맞지 않아 실패하고, 빈 문맥에서 $`\lambda.\,\#0`을 $`\Pi\,\#0.\,\#0`에 대해 검사하는 것은 정의역 $`\#0`이 범위를 벗어나서 실패한다.

*더 읽을거리 · 양방향 타입 검사.* Mimram은 §4.4.5에서 단순 타입 람다 계산의 양방향 타입 검사를 제시하고, Nederpelt와 Geuvers는 §2.8에서 $`\lambda{\to}`의 타입 검사를 다룬다. Dunfield와 Krishnaswami는 "Bidirectional Typing"(ACM Computing Surveys, 2021)에서 이 방법과 그 설계 선택을 개관한다. 그 개관의 용어로 말하면, 우리의 추상화 규칙은 주석 없는 λ의 표준 검사 규칙이고, 검사에서 합성으로 넘어가는 규칙은 *포섭*(subsumption) 규칙이다. 다만 여기서는 부분 타입 대신 변환을 쓴다.

*더 읽을거리 · 증명이 딸린 응답.* 성공 응답마다 유도를 담은 부분 타입이므로 검사기는 정당화되지 않은 성공을 돌려줄 수 없다. 이것은 타입 없는 검사기에 대해 건전성 정리를 따로 증명하는 방법의 가벼운 대안이며, [20장](chapter-20/index.html)에서 보듯 공개 인터페이스의 건전성은 응답을 풀어 보는 것만으로 따라 나온다.

# 출처와 형식화
%%%
tag := "ch19-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, 2026-12-03 편집본. 양방향 타입 검사는 §4.4.5(227쪽), Π 타입의 규칙은 §8.1.10(377쪽). [§4.4.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=227) · [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)

Rob Nederpelt·Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §2.8(50쪽), $`\lambda{\to}`의 타입 검사. [도서 DOI](https://doi.org/10.1017/CBO9781139567725) · [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *정의 19.1–19.7.* 자체 진술. 두 모드는 Mimram §4.4.5를 따르고, 깊이와 연료의 상한은 이 과정에서 정했다.
* *예 19.1–19.3.* Lean으로 검사됨 (`piResult`, 공개 진술 안의 예 19.2 검사, `aliasAccepted`, `aliasExhausted`).
* *연습문제 19.1–19.7.* Lean으로 검사됨 (`head`, `compareHeads`, `synth`, `checks`, `classify`, `fuelBoundary`).
