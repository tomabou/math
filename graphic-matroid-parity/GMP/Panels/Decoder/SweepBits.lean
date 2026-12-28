import GMP.Panels.Decoder.Stroke

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Stroke

open GMP.Tour
variable (S : Stroke p)


theorem self_left (i : Fin p) : ¬S.inside i (S.lo i) := by simp [inside]

theorem self_right (on : S.tree x = true) : S.inside x (S.hi x) :=
  ⟨on,S.proper x,le_rfl⟩

theorem bit_one (on : S.tree x = true) : S.bit x (S.hi x) = 1 := ite_eq_left (S.self_right on)

theorem common (on : S.tree x = true) (ne : x ≠ y) :
    S.inside y (S.lo x) ↔ S.inside y (S.hi x) := by
  by_cases yn : S.tree y = true
  · have a := S.nested x y on yn
    have b := S.nested y x yn on
    have l : S.lo x ≠ S.lo y := fun eq => ne (S.opens eq)
    have r : S.hi x ≠ S.hi y := fun eq => ne (S.closes eq)
    have f := S.apart x y
    have g := S.apart y x
    have j := S.proper x
    simp only [inside,yn,true_and]
    omega
  simp [inside,yn]

theorem open_same (on : S.tree x = true) (y : Fin p) :
    S.inside y (S.hi x) ↔ S.after y (S.lo x) := by
  by_cases eq : x=y
  · subst y
    simp [inside,after,on,S.proper x]
  rw [← S.common on eq]
  have l : S.lo x ≠ S.lo y := fun e => eq (S.opens e)
  have f := S.apart x y
  unfold inside after
  exact and_congr_right fun _ => by omega

theorem close_same (on : S.tree x = true) (y : Fin p) :
    S.inside y (S.lo x) ↔ S.after y (S.hi x) := by
  by_cases eq : x=y
  · subst y
    simp [inside,after]
  rw [S.common on eq]
  have r : S.hi x ≠ S.hi y := fun e => eq (S.closes e)
  have g := S.apart y x
  unfold inside after
  exact and_congr_right fun _ => by omega

theorem skip_same (off : S.tree x = false) (b : Bool) (y : Fin p) :
    S.inside y (S.rank (x,b)) ↔ S.after y (S.rank (x,b)) := by
  by_cases eq : x=y
  · subst y
    simp [inside,after,off]
  have l : S.lo x ≠ S.lo y := fun e => eq (S.opens e)
  have r : S.hi x ≠ S.hi y := fun e => eq (S.closes e)
  have f := S.apart x y
  have g := S.apart y x
  cases b <;> simp only [low,high,inside,after] <;> exact and_congr_right fun _ => by omega

end Stroke

end GMP.Panels.Decoder
