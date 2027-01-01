import FastLDMI.DTree.Meet

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Reading the parent response from one inverse column -/

variable {Q : Rep V K} {v : Signals g K} {t : Bool → K} {z : V → K}

theorem result_of (n : f h = 1) (s : Clear (bar (r h)) (look h f r) B Q)
    (p : On Q (flow (look h f r) B t z))
    (e : bar (r h) *ᵥ t + look h f r *ᵥ z = Star.unitVec K true)
    (d : t true = 0) : Meets (fuse h f B * Q) h r (reply h z (-t false)) := by
  have u : f ⬝ᵥ z = 0 := by
    rw [bar_mul] at e
    simpa [look,Star.target,d,Star.unitVec,mulVec] using congrFun e false
  have w : r ⬝ᵥ reply h z (-t false) = 1 := by
    rw [reply_test]
    rw [bar_mul] at e
    simpa [look,Star.target,d,Star.unitVec,mulVec] using congrFun e true
  let x := flow (look h f r) B t z
  have a : pos (slide B *ᵥ x) = z := by rw [slide_mv]; rfl
  have b : mom (slide B *ᵥ x) = (-t false) • f := by
    rw [slide_mv]
    change B *ᵥ z + (-((look h f r)ᵀ *ᵥ t) - B *ᵥ z) = _
    rw [look_mul,d,zero_smul,add_zero,neg_smul,add_sub_cancel]
  have q := p.map (fuse h f B)
  rw [fuse,← mulVec_mulVec] at q
  apply Meets.mk' (s.tests n) (w ▸ one_ne_zero) q
  · rw [probe_result n b,a]
  exact (fan_Y n).mpr ⟨by rw [a]; exact u,_,b⟩

def output (a : Heads g) (v : Signals g K) (h : V) (x : Axes Bool I → K) :=
  reply h (pin a v *ᵥ (x ∘ inr)) (-x (inl false))

theorem Lines.report (l : Lines a v P) (n : f h = 1) (b : Alt B)
    (u : IsUnit (table a v (bar (r h)) (look h f r) B).det) :
    Meets (fuse h f B * direct g P) h r
      (output a v h (((table a v (bar (r h)) (look h f r) B)⁻¹).col (inl true))) := by
  have e : Star.unitVec K (inl true : Axes Bool I) = Sum.elim (Star.unitVec K true) 0 := by
    funext i
    rcases i with i|i <;> simp [Star.unitVec,Pi.single_apply]
  have z := solve_column u (inl true)
  rw [e] at z
  obtain ⟨p,j⟩ := (table_system ..).mp z
  exact result_of n (l.clear.mp u) (l.on.mpr ⟨_,rfl,j⟩) p
    ((inv_alt (table_alt _ _ (bar_alt _) b _) u).diag _)

end
end FastLDMI.DTree
