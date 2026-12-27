import WLMI.PivotBits.TraceEntry
import WLMI.PivotBits.TracePlain

/-! # All predecessor choices, including arbitrary untyped label arguments -/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.Model
variable {k r n : ℕ} {x : V} {a b : Twin.Tree}

def Both (k : ℕ) (x : V) := Cells k x.fst.fst ∧ Cells k x.snd.fst

theorem atPivot (r n : ℕ) (ha : plain a = true) (hb : plain b = true)
    (h : Cells k (out a x)) :
    OK k (.seq (.pair a b) (tree (Build.pivotCode (K:=ℚ) (r:=r) (n:=n)).program)) x := by
  apply seq (pair (free ha) (free hb))
  rw [out_pair]
  exact pivot r n h

theorem insert (r n : ℕ) (h : Both k x.fst.snd.fst) :
    OK k (tree (Build.insertCode (K:=ℚ) (r:=r) (n:=n)).program) x := by
  apply seq
  · apply pair
    · apply pair
      · apply atPivot r n; rfl; rfl; simplifyOut; exact h.1
      · apply free; apply rep_plain <;> rfl
    · apply pair
      · apply atPivot r n; rfl; rfl; simplifyOut; exact h.2
      · apply free; apply rep_plain <;> rfl
  · exact free rfl

theorem slide (r n : ℕ) (h : Both k x.fst.fst.fst.snd.fst) :
    OK k (tree (Build.slideCode (K:=ℚ) (r:=r) (n:=n)).program) x := by
  apply seq
  · apply pair
    · apply pair
      · apply pair
        · apply atPivot r n; rfl; rfl; simplifyOut; exact h.1
        · apply free; apply rep_plain <;> rfl
      · apply pair
        · apply atPivot r n; rfl; rfl; simplifyOut; exact h.2
        · apply free; apply rep_plain
          · apply rep_plain <;> rfl
          · rfl
          · rfl
    · exact free rfl
  · exact free rfl

theorem keep (r n : ℕ) (h : Both k x.fst.fst.snd.fst) :
    OK k (tree (Build.keepCode (K:=ℚ) (r:=r) (n:=n)).program) x := by
  apply opt
  · exact free rfl
  · exact free rfl
  · intro y _
    exact slide r n h

theorem hit (r n : ℕ) (h : Both k x.fst.snd.fst) :
    OK k (tree (Build.moveHitCode (K:=ℚ) (r:=r) (n:=n)).program) x := by
  apply opt
  · exact free rfl
  · exact insert r n h
  · intro y _
    exact keep r n h

theorem move (r n : ℕ) (h : Both k x.snd.fst) :
    OK k (tree (Build.moveCode (K:=ℚ) (r:=r) (n:=n)).program) x := by
  apply opt
  · exact free rfl
  · exact free rfl
  · intro y _
    exact hit r n h

end WLMI.PivotBits.TraceCheck
