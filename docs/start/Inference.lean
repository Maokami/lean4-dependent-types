import Typing
namespace Workbook

def infer (Γ : Ctx) : Tm → Option Ty := by
  skip

theorem infer_complete (h : HasType Γ e A) : infer Γ e = some A := by
  skip

theorem infer_sound (e : Tm) {Γ A} (h : infer Γ e = some A) : HasType Γ e A := by
  skip

theorem infer_iff : infer Γ e = some A ↔ HasType Γ e A := by
  skip

-- 확인 문제 · 거짓 조건의 선택되지 않는 가지에 함수를 넣으면 추론은 성공하는가?
theorem mixedBranches : infer [] (.gate (.lit false) (.lam .bit (.var 0)) (.lit true)) = none := by
  skip

end Workbook
