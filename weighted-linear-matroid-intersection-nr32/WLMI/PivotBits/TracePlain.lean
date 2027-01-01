import WLMI.PivotBits.TraceBase

/-! # Transport through extensional casts in the compiled update command -/
noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.Model
variable {X Y : Type} {r n : ℕ}
theorem cast_program {f g : X → Y} {a : ℕ} (h : Build ℚ f a = Build ℚ g a)
    (p : Build ℚ g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

theorem change_plain : plain (tree (Build.changeCell (K:=ℚ) (X:=X) (n:=n)).program) = true := by
  unfold Build.changeCell Build.limit Build.table
  simp only [tree,plain]
  rw [cast_program]
  · rfl
  · funext x
    simp only [Function.update_apply]

theorem rep_plain {f : X → Fin n → Y} {i : X → Fin n} {g : X → Y} {a b c}
    (p : Build ℚ f a) (u : Build ℚ i b) (q : Build ℚ g c)
    (hp : plain (tree p.program) = true) (hu : plain (tree u.program) = true)
    (hq : plain (tree q.program) = true) :
    plain (tree (Build.replace p u q).program) = true := by
  change (plain (tree p.program) && (plain (tree u.program) && plain (tree q.program)) &&
    plain (tree (Build.changeCell (K:=ℚ) (X:=Y) (n:=n)).program)) = true
  rw [hp,hu,hq,change_plain]
  rfl
end WLMI.PivotBits.TraceCheck
