# 8장 풀이

새 몸은 `#3`이다. 바깥 #2의 자리가 안쪽 문맥에서 한 칸 밀린다. 새 바인더 자신의 #0은 `liftSub`의 첫 가지가 보존한다. [전체 Lean 답안](./Binding.lean) · [실습](../binding.md)

## 확인 문제 복기

`rename` Nat.succ가 람다 본문의 인덱스 0과 1을 각각 어디로 보내는가?

0은 람다가 새로 묶은 자리라 유지한다. 1은 바깥 문맥의 0을 가리키므로 바깥 이동 후 바인더 한 층을 더해 2가 된다.

```lean
theorem renameAcrossBinder : rename Nat.succ (.lam .bit (.app (.var 0) (.var 1))) = .lam .bit (.app (.var 0) (.var 2)) :=
  rfl
```
