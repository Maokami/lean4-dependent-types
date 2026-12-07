# 출고 증빙 풀이

가정 ship은 Packed를 요구한다. 지금 손에 있는 scan은 Scanned이므로 pack을 한 번 적용한 뒤 ship에 전달한다. `ship (pack scan)`을 세 인자의 함수 몸체로 쓰면 중간 타입 Packed가 두 규칙을 잇는다. 전술에서는 apply ship 다음 목표가 Packed, apply pack 다음 목표가 Scanned로 바뀐다. ship scan은 Scanned를 Packed 자리에 넣어 실패한다. [검산한 두 증명](FirstProof.lean) · [다음 장](../cases.md)

## 확인 문제 복기

출고 증명을 영수증 발급 규칙에 건넨다. 이 규칙은 어느 명제의 증명을 받는가?

`dispatchTerm g f a`의 타입이 `C`이므로 영수증 규칙에 넘길 수 있다. f와 g를 바꾸면 첫 인자에서 요구하는 중간 타입이 달라진다.

```lean
theorem dispatchReceipt {A B C D : Prop} (f : A → B) (g : B → C) (receipt : C → D) (a : A) : D :=
  receipt (dispatchTerm g f a)
```
