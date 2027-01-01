import WLMI.PivotBits.TracePlain

/-! # The full deterministic search has no nonlinear arithmetic -/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.Model
variable {r n : ℕ} {a b c : Twin.Tree}
theorem cat (ha : plain a = true) (hb : plain b = true) : plain (.seq a b) = true := by
  rw [plain,ha,hb]; rfl
theorem fork (ha : plain a = true) (hb : plain b = true) : plain (.pair a b) = true := by
  rw [plain,ha,hb]; rfl
theorem choose (ha : plain a = true) (hb : plain b = true) (hc : plain c = true) :
    plain (.option a b c) = true := by
  rw [plain,ha,hb,hc]; rfl
theorem timesLoop (ha : plain a = true) (hb : plain b = true) :
    plain (.repeatUntil n a b) = true := by
  rw [plain,ha,hb]; rfl

theorem exit : plain (tree (Build.exitCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by
  apply cat
  · apply cat
    · apply fork
      · rfl
      · apply fork
        · apply rep_plain <;> rfl
        · rfl
    · rfl
  · rfl

theorem grow : plain (tree (Build.growCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by
  apply cat
  · apply fork
    · apply rep_plain <;> rfl
    · apply fork <;> apply rep_plain <;> rfl
  · rfl

theorem next : plain (tree (Build.continueCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by
  apply choose
  · rfl
  · rfl
  · exact grow

theorem tick : plain (tree (Build.tickCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by
  apply choose
  · rfl
  · rfl
  · apply choose
    · rfl
    · exact exit
    · exact next

theorem search : plain (tree (Build.searchCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by
  apply choose
  · apply timesLoop
    · rfl
    · apply cat
      · rfl
      · exact tick
  · rfl
  · rfl
end WLMI.PivotBits.TraceCheck
