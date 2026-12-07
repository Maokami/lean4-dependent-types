-- English SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
-- Terminology SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
import DTBook.Disclosure
import DTBook.Translations.Ch17
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "자기 자신을 담지 않는 우주" =>
%%%
tag := "ch18"
file := "chapter-18"
%%%

[16장](chapter-16/index.html)의 규칙 `sort`는 $`\mathsf{U}_i:\mathsf{U}_{i+1}`을 주므로 우주들은 계층 $`\mathsf{U}_0:\mathsf{U}_1:\mathsf{U}_2:\cdots`을 이룬다. 더 단순하게 설계하면 자기 자신까지 포함해 모든 타입을 담는 우주 $`\mathsf{U}` 하나를 두고 공리 $`\mathsf{U}:\mathsf{U}`를 둘 수도 있다. Martin-Löf의 첫 타입 이론이 바로 그렇게 했고, 그 이론은 모순이다. Girard의 역설은 $`\mathsf{U}:\mathsf{U}`로부터 모든 타입의 항을 만들어 낸다. 계층은 각 우주를 더 큰 우주에만 놓음으로써 이 역설을 피한다.

우리 체계에서 $`\mathsf{U}_i:\mathsf{U}_i`를 직접 결론으로 내는 규칙은 없다. 그러나 유도는 [17장](chapter-17/index.html)의 변환 규칙으로 끝날 수 있고, 변환은 타입을 바꾼다. 변환을 여러 번 거쳐 $`\mathsf{U}_i`의 타입 $`\mathsf{U}_{i+1}`이 $`\mathsf{U}_i` 자신으로 바뀔 수는 없을까? 유도의 마지막 규칙을 역전하는 것만으로는 답할 수 없다. `conv`는 몇 번이든 적용될 수 있고, 적용할 때마다 옛 타입과 새 타입이 합류하기만 하면 되기 때문이다.

이 물음에 답하려면 축약에 관한 두 사실이 필요하다. 우주는 전혀 축약되지 않는다. 그리고 약한 머리 축약은 결정적이므로 같은 식에서 출발한 두 축약 경로는 비교 가능하다. 한쪽이 다른 쪽의 앞부분이다. 두 사실을 합치면 두 우주는 같을 때에만 합류한다. 그다음 타입 유도에 대한 귀납법으로 $`\mathsf{U}_i`의 모든 타입이 $`\mathsf{U}_{i+1}`로 축약됨을 보인다.

이 장을 마치면 합류하는 우주는 레벨이 같다는 것과, 어떤 문맥에서도 $`\mathsf{U}_i:\mathsf{U}_i`를 유도할 수 없다는 것을 증명할 수 있다.

# 우주는 정규형이다
%%%
tag := "ch18-s1"
%%%

축약 걸음이 나가지 않는 식을 *정규형*(normal form)이라고 한다. 정의 17.1의 어떤 규칙도 왼쪽에 우주가 오지 않으므로 모든 우주는 정규형이다.

*보조정리 18.1 (우주는 축약되지 않는다).* $`\mathsf{U}_i\to^* v`이면 $`v=\mathsf{U}_i`이다.

$`\mathsf{U}_i`에서 출발하는 경로는 비어 있거나 $`\mathsf{U}_i`에서 나가는 걸음으로 시작하는데, 그런 걸음은 없다. 증명은 연습문제 18.1이다.

*따름정리 18.2.* $`\mathsf{U}_i`와 $`\mathsf{U}_j`가 합류하면 $`i=j`이다.

공통 도착점 $`w`는 보조정리 18.1에 따라 $`w=\mathsf{U}_i`이고 $`w=\mathsf{U}_j`이며, 생성자 `E.univ`는 단사다. 증명은 연습문제 18.2이다.

*예 18.1.* 계층은 레벨마다 다음 단계를 가진다. `sort`로 $`[\,]\vdash\mathsf{U}_i:\mathsf{U}_{i+1}`이다.

```lean
namespace Core

theorem higher : Has Path [] (.univ i) (.univ (i+1)) := .sort
```

# 결정성과 비교 가능한 경로
%%%
tag := "ch18-s2"
%%%

*보조정리 18.3 (결정성).* $`a\to b`이고 $`a\to c`이면 $`b=c`이다.

*증명.* $`a\to b`의 유도에 대한 귀납법으로 증명하고, $`a\to c`의 유도는 경우 분석한다. 두 걸음이 같은 규칙을 쓰면 결과가 같으며, `fn`의 경우에는 귀납가정을 쓴다. β와 `fn`은 한 식에 함께 적용될 수 없다. `fn`을 쓰려면 함수 자리의 람다 추상화에서 걸음이 나가야 하는데 람다 추상화는 축약되지 않는다. δ는 $`c_0`에만 적용되며, 거기에는 다른 규칙이 적용되지 않는다. $`\square`

*보조정리 18.4 (비교 가능한 경로).* $`a\to^* b`이고 $`a\to^* c`이면 $`b\to^* c`이거나 $`c\to^* b`이다.

*증명.* 모든 $`c`에 대해, 경로 $`a\to^* b`에 대한 귀납법으로 증명한다. 경로가 비어 있으면 둘째 경로가 $`b`에서 $`c`로 가는 경로다. 그렇지 않으면 경로는 $`a\to u`로 시작해 $`u\to^* b`로 이어진다. 둘째 경로가 비어 있으면 $`c=a`이고, $`a\to u\to^* b`가 $`c`에서 $`b`로 가는 경로다. 둘째 경로가 $`a\to u'`로 시작하면 보조정리 18.3에 따라 $`u'=u`이고, 둘째 경로의 나머지에 $`u\to^* b`의 귀납가정을 적용한다. $`\square`

*보조정리 18.5 (이어 붙이기).* $`a\to^* b`이고 $`b\to^* c`이면 $`a\to^* c`이다.

이 세 보조정리는 제공한다. 이 장 안에서만 쓰는 비공개 보조정리다.

```lean
-- A sort can only acquire types in the conversion class of its successor.
private theorem red_unique (h : Red a b) (k : Red a c) : b = c := by
  induction h generalizing c <;> cases k <;> first
    | rfl
    | solve_by_elim [congrArg]
    | exact False.elim (show False by cases ‹Red (.lam _) _›)

private theorem comparable (p : Path a b) (q : Path a c) : Path b c ∨ Path c b := by
  induction p generalizing c with
  | refl => exact .inl q
  | cons h _ ih =>
    cases q with
    | refl => exact .inr (.cons h ‹_›)
    | cons k rest => cases red_unique h k; exact ih rest

private theorem append (p : Path a b) (q : Path b c) : Path a c := by
  induction p with
  | refl => exact q
  | cons s _ ih => exact .cons s (ih q)
```

보조정리 18.4는 결정성에 기댄다. 어느 redex든 줄일 수 있는 완전한 β 축약은 결정적이지 않으며, 같은 항에서 출발한 두 경로가 비교 가능하지 않을 수 있다. 그런 관계에서는 합류성(Church–Rosser 성질)이 같은 역할을 하며, 증명하기가 더 어렵다.

# 자기 자신을 담는 우주는 없다
%%%
tag := "ch18-s3"
%%%

*보조정리 18.6 (우주의 타입).* $`\Gamma\vdash t:A`이고 $`t=\mathsf{U}_i`이면 $`A\to^*\mathsf{U}_{i+1}`이다.

*증명.* $`\Gamma\vdash t:A`의 유도 $`D`에 대한 귀납법으로 증명한다. 등식 $`t=\mathsf{U}_i`를 판단 안에 넣지 않고 따로 가정으로 두어, 귀납법이 임의의 주어 $`t`를 갖는 유도 전체에 걸치게 한다. `conv`의 경우 전제의 주어가 같으므로 거기에 귀납가정을 쓸 수 있다.

* *경우* `sort`. 이때 $`t=\mathsf{U}_k`이고 $`A=\mathsf{U}_{k+1}`이다. 등식에서 $`k=i`이므로 빈 경로로 충분하다.
* *경우* `conv`. 전제는 $`D':\Gamma\vdash t:A'`와, $`A'\to^* w`이고 $`A\to^* w`인 공통 도착점 $`w`이다. $`D'`의 귀납가정은 $`A'\to^*\mathsf{U}_{i+1}`이다. $`A'`에서 출발한 두 경로에 보조정리 18.4를 적용하면 $`\mathsf{U}_{i+1}\to^* w`이거나 $`w\to^*\mathsf{U}_{i+1}`이다. 앞의 경우 보조정리 18.1에 따라 $`w=\mathsf{U}_{i+1}`이므로 $`A\to^* w`가 바로 필요한 경로다. 뒤의 경우 보조정리 18.5로 $`A\to^* w`와 $`w\to^*\mathsf{U}_{i+1}`을 잇는다.
* *나머지 경우.* 결론의 주어가 변수, 이름, 곱, 추상화, 적용 가운데 하나이므로 $`t=\mathsf{U}_i`와 모순이다. $`\square`

*정리 18.7 (자기 소속 불가).* 모든 문맥 $`\Gamma`와 레벨 $`i`에 대해 판단 $`\Gamma\vdash\mathsf{U}_i:\mathsf{U}_i`는 유도할 수 없다.

*증명.* $`t=A=\mathsf{U}_i`로 보조정리 18.6을 쓰면 $`\mathsf{U}_i\to^*\mathsf{U}_{i+1}`이다. 보조정리 18.1에서 $`\mathsf{U}_{i+1}=\mathsf{U}_i`, 따라서 $`i+1=i`인데 이는 불가능하다. $`\square`

정리 18.7은 판단 하나를 배제할 뿐이다. 타입 체계가 무모순이라는 증명은 아니다. 무모순성은 닫힌 항이 없는 타입이 있다는 주장이며, 정규화 같은 훨씬 강한 논증이 필요하다.

# 연습문제
%%%
tag := "ch18-s4"
number := false
%%%

연습문제는 아래 Lean 편집기에서 풀거나 이 장의 코드를 로컬에 복사해 푼다. `sorry`마다 완성할 증명이 하나씩 있다.

*18.1.* 보조정리 18.1을 증명하라.

```lean -keep
theorem univNormal (p : Path (.univ i) v) : v = .univ i := by
  sorry
```

:::disclosure
힌트

경로에 대해 경우 분석을 한다. 비어 있지 않은 경우 첫 걸음은 우주에서 출발하며, 그 걸음에 대한 경우 분석은 아무 경우도 남기지 않는다.
:::

*18.2.* 따름정리 18.2를 증명하라. 특히 $`\mathsf{U}_2`와 $`\mathsf{U}_3`에서 출발하는 축약 경로가 같은 식에 도달할 수 있는가?

```lean -keep
theorem apart (h : Join Path (.univ i) (.univ j)) : i = j := by
  sorry
```

:::disclosure
힌트

합류를 공통 도착점과 두 경로로 분해하고, 두 경로에 모두 `univNormal`을 적용한 뒤 단사성 보조정리 `E.univ.inj`를 쓴다.
:::

*18.3.* 보조정리 18.6을 증명하라.

```lean -keep
private theorem sortClass (h : Has Path Γ t A) (eq : t = .univ i) : Path A (.univ (i+1)) := by
  sorry
```

:::disclosure
힌트

`induction h`를 쓴다. `sort`의 경우 `cases eq`가 레벨을 맞춘다. `conv`의 경우 합류를 분해하고 귀납가정과 왼쪽 경로에 `comparable`을 적용한다. 나머지 경우는 모두 `cases eq`로 닫힌다.
:::

:::disclosure
힌트 2

`comparable`은 `Red`의 한 걸음 결정성(보조정리 18.3)을 쓴다. 이것은 이 약한 머리 축약의 성질이지 β 축약 일반의 성질이 아니다.
:::

*18.4.* 정리 18.7을 증명하라.

```lean -keep
theorem noSelf (i : Nat) : ¬ Has Path Γ (.univ i) (.univ i) := by
  sorry
```

:::disclosure
힌트

`sortClass`에 `rfl`을 주어 적용한 다음 `univNormal`과 `E.univ.inj`를 쓴다. 남는 자연수 등식은 `omega`가 닫는다.
:::

*18.5.* $`\mathsf{U}_1`과 $`\mathsf{U}_2`에 공통 도착점이 있다고 하자. 어떤 자연수 등식이 따라 나오는가? 답을 예측한 뒤 그 가정을 반박하라.

```lean -keep
theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) := by
  sorry
```

:::disclosure
힌트

따름정리 18.2가 가정을 `cases`로 반박할 수 있는 등식으로 바꾼다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch18-s5"
number := false
%%%

*18.1.* 빈 경로는 $`\mathsf{U}_i`에서 끝나고, 비어 있지 않은 경로라면 우주에서 나가는 걸음으로 시작해야 한다.

```lean
theorem univNormal (p : Path (.univ i) v) : v = .univ i := by
  cases p with
  | refl => rfl
  | cons s _ => cases s
```

*18.2.* 두 우주에서 나가는 경로가 모두 비어 있으므로 공통 도착점은 두 우주와 모두 같다. $`\mathsf{U}_2`와 $`\mathsf{U}_3`에 공통 도착점이 있다면 $`2=3`이 되므로 불가능하다.

```lean
theorem apart (h : Join Path (.univ i) (.univ j)) : i = j := by
  obtain ⟨v,l,r⟩ := h
  exact E.univ.inj ((univNormal l).symm.trans (univNormal r))
```

*18.3.* 증명은 보조정리 18.6의 경우 나눔을 따른다.

```lean
private theorem sortClass (h : Has Path Γ t A) (eq : t = .univ i) : Path A (.univ (i+1)) := by
  induction h with
  | sort => cases eq; exact .refl
  | conv _ j ih =>
    obtain ⟨w,l,r⟩ := j
    cases comparable (ih eq) l with
    | inl p => cases univNormal p; exact r
    | inr p => exact append r p
  | _ => cases eq
```

*18.4.* 보조정리 18.6과 보조정리 18.1에서 $`i+1=i`를 얻는다.

```lean
theorem noSelf (i : Nat) : ¬ Has Path Γ (.univ i) (.univ i) := by
  intro h
  have bad := E.univ.inj (univNormal (sortClass h rfl))
  omega
```

*18.5.* 두 우주가 모두 정규형이므로 `apart`가 레벨 등식 $`1=2`를 준다. 양변이 모두 후속자로 시작하므로 후속자의 단사성으로 $`0=1`을 얻고, 여기서 0과 후속자가 충돌한다. `cases`가 이 두 단계를 수행한다.

```lean
theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) :=
  fun h => by cases apart h
```

[19장](chapter-19/index.html)에서는 이런 우주와 곱을, 정해진 만큼의 계산만 허용받은 프로그램으로 검사한다.

*이 장의 공개 진술.*

```lean
example (p : Path (.univ i) v) : v = .univ i := univNormal p
example : Has Path [] (.univ i) (.univ (i+1)) := higher
example : ¬ Has Path Γ (.univ i) (.univ i) := noSelf i
example (h : Join Path (.univ i) (.univ j)) : i = j := apart h

end Core
```

*더 읽을거리 · 역설.* Mimram은 §8.2.1에서 타입들의 타입의 역할을 설명하고, §8.2.2에서 $`\mathsf{Type}:\mathsf{Type}`인 타입 이론 안에서 Russell의 역설을 유도하며, §8.2.3에서 Girard의 역설을 제시한다. §8.2.4의 해결책은 여기서처럼 우주의 계층이다.

*더 읽을거리 · 두 sort와 계층.* [15장](chapter-15/index.html)의 λ-큐브는 공리 $`\ast:\square` 하나와 두 sort를 쓰며, $`\square`에는 타입이 없다. Nederpelt와 Geuvers는 §4.2에서 이 두 sort 제시의 sort 규칙을 다룬다. 계층은 두 sort를 $`\mathsf{U}_0,\mathsf{U}_1,\ldots`로 바꾸어 모든 우주가 타입을 갖게 한다. Lean의 우주 `Sort u`도 이런 계층을 이룬다.

# 출처와 형식화
%%%
tag := "ch18-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, 2026-12-03 편집본. 타입들의 타입은 §8.2.1(380쪽), Girard의 역설은 §8.2.3(384쪽), 우주의 계층은 §8.2.4(388쪽). [§8.2.1](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=380) · [§8.2.3](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=384) · [§8.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=388)

Rob Nederpelt·Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §4.2(88쪽), 두 sort 규칙과의 비교. [도서 DOI](https://doi.org/10.1017/CBO9781139567725) · [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *보조정리 18.1과 따름정리 18.2.* 자체 진술. Lean으로 검사됨 (`univNormal`, `apart`).
* *예 18.1.* Lean으로 검사됨 (`higher`).
* *보조정리 18.3–18.5.* 자체 진술. Lean으로 검사됨 (비공개 보조정리 `red_unique`, `comparable`, `append`).
* *보조정리 18.6.* 자체 진술. Lean으로 검사됨 (비공개 보조정리 `sortClass`).
* *정리 18.7.* 자체 진술. Mimram §8.2.4와 비교하라. Lean으로 검사됨 (`noSelf`).
* *연습문제 18.5.* Lean으로 검사됨 (`apartOneTwo`).
