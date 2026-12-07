# 5장 풀이

위치 번호는 0, 1, 2이므로 마지막 위치의 증명은 2 < 3을 요구한다. 그 위치가 가리키는 값은 47이다. ⟨3, by decide⟩를 Fin 3으로 만들려면 3 < 3이 필요해서 위치를 만드는 단계에서 실패한다.

push 뒤 타입은 Vector Nat (3 + 1)이고 계산하면 Vector Nat 4다. 이제 3 < 4이므로 같은 번호로 Fin 4를 만들 수 있고 새 도장 59를 얻는다. stale의 오른쪽에는 길이가 4인 줄이 있으므로 선언도 Vector Nat 4여야 한다. Nat이라는 원소 타입이 일치하더라도 길이 인덱스 3과 4는 같아지지 않는다. 빈 줄의 위치 0에서는 0 < 0의 증명을 만들 수 없다.

[검산 파일](Slots.lean)을 `lean docs/solutions/Slots.lean`으로 실행해 두 도장과 새 길이 식을 확인한다. [다음 장 · 범위 검사기](../bound.md)

## 확인 문제 복기

길이가 4가 된 뒤 위치 2를 다시 읽으면 어떤 값인가?

push는 기존 위치 2를 보존하고 59를 위치 3에 쓴다. 위치 숫자가 같아도 `longer`를 읽을 때 필요한 증명은 2 < 4다.

```lean
theorem previousLast : readStamp longer ⟨2, by decide⟩ = 47 :=
  rfl
```
