import Rank2.Forest.FramePad
import Rank2.Forest.FrameSeries

/-! Paid initialization of a padded frame by reusing old entries
and inserting coordinate vectors. No arithmetic is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Padding
open Matrix Code Run Program

variable {I J D N K : Type} [Field K] [DecidableEq K] [DecidableEq D]
    {A : Wire} {g : Gauge K} {x : A K} {h : ℕ}
    {M : Matrix I J K} {F : Data I J K} {m : Bank A I J} {r : Program.Input A I J}

def arrange (E : I ⊕ D ≃ N) (m : Bank A I J) : Bank A N J :=
  fun i j => match E.symm i with
  | .inl k => m k j
  | .inr _ => .lit false

def left (E : I ⊕ D ≃ N) (a : Bank A I I) : Bank A N N :=
  fun i j => match E.symm i, E.symm j with
  | .inl k, .inl l => a k l
  | .inr c, .inr d => .lit (decide (c = d))
  | _,_ => .lit false

omit [DecidableEq D] in
theorem arranged (E : I ⊕ D ≃ N) (hm : Delivers g m x M 4 h) (hh : 2 ≤ h) :
    Delivers g (arrange E m) x (extendTo E M) 4 h := by
  intro i j
  simp only [arrange,extendTo,pad,submatrix_apply,id_eq]
  cases E.symm i
  · exact hm _ _
  · exact (Gives.zero g x).weaken (by decide) hh

theorem left_ok (E : I ⊕ D ≃ N) (hr : Ready g r x F 4 h) (hh : 2 ≤ h) :
    Delivers g (left E r.left) x (liftTo E F).left 4 h := by
  intro i j
  simp only [left,liftTo,reindex,enlarge,submatrix_apply]
  cases E.symm i <;> cases E.symm j
  · exact hr.left _ _
  · exact (Gives.zero g x).weaken (by decide) hh
  · exact (Gives.zero g x).weaken (by decide) hh
  · next c d =>
    simp only [fromBlocks_apply₂₂,Matrix.one_apply]
    by_cases he : c = d
    · simp only [he,decide_true,↓reduceIte]
      exact (Gives.one g x).weaken (by decide) hh
    · simp only [he,decide_false,↓reduceIte]
      exact (Gives.zero g x).weaken (by decide) hh

variable [Fintype N] [Fintype J]

def prepare (E : I ⊕ D ≃ N) (m : Bank A I J) (r : Program.Input A I J) :
    Code A (Program.Live N J) :=
  .pair (.matrix (arrange E m)) (.pair (.matrix (left E r.left)) (.matrix (arrange E r.rows)))

def prepareW (n j : ℕ) := matCost n j 4 + (matCost n n 4 + matCost n j 4)

theorem prepared (E : I ⊕ D ≃ N) (hm : Delivers g m x M 4 h)
    (hr : Ready g r x F 4 h) (hh : 2 ≤ h) :
    Meets ((prepare E m r).run (height g) x) (live (extendTo E M) (liftTo E F))
      (prepareW (Fintype.card N) (Fintype.card J)) h := by
  have a := (arranged E hm hh).pack
  have b := (left_ok E hr hh).pack
  have c := (arranged E hr.rows hh).pack
  exact (pair_meets a (pair_meets b c)).weaken le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl))

end Rank2.Forest.Frame.Padding
