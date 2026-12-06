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

end Workbook
