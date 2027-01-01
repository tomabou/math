import FastLDMI.Canopy.Lift

/-! # Moving the common basis back to the bottom layer -/
open Matrix
open scoped Matrix
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} (d : Slot W k) (w : Unroll.Path (plant S) U s)
  {i j : I ⊕ I} {a : Fin k} {t : ℕ}
noncomputable section
open Polar

theorem restored (p : Alt S.mat) (n : ℕ) :
    (shift w n)ᵀ * (transformed w n * shift w n) = transformed w 0 := by
  have u : IsUnit (w.L n).det := (w.valid n).unit p
  have e : (w.L n)⁻¹ * shift w n = (w.L 0)⁻¹ := by
    rw [shift,← Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.one_mul]
  rw [transformed,Table.inBasis,Matrix.mul_assoc,e,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← transpose_mul,e]
  rfl

def term (n : ℕ) (i j : I ⊕ I) (x y : Axes T I) :=
  shift w n x (inr i) * (transformed w n x y * shift w n y (inr j))

theorem open_shift (n : ℕ) (i j : I ⊕ I) :
    (∑ x, ∑ y, term w n i j x y) =
      ((shift w n)ᵀ * (transformed w n * shift w n)) (inr i) (inr j) := by
  simp only [term,Matrix.mul_apply,transpose_apply,mul_sum]

theorem no_term (n : ℕ) (l : n ≤ k) (i : I ⊕ I) (t : T) :
    shift w n (inl t) (inr i) = 0 := by
  apply (shift_block w n l).zero
  intro h
  have c := (w.valid n).real (inl t)
  have v := c.face
  have e : group (w.x n) (inl t) (inr i) := h.symm
  generalize (w.x n).nodes ((w.x n).m (inl t)) = z at c
  cases c with
  | point q => exact Sum.inr_ne_inl ((q.singleton _).mp e |>.trans
      ((q.singleton _).mp (group_self _ _)).symm)
  | pair q =>
    rcases (q.two _).mp (group_self _ _) with v|v
    · exact q.ne (v.symm.trans (show inl t = (plant S).mate _ by rw [← v]; rfl))
    have b := congrArg (plant S).mate v
    rw [q.returnTo] at b
    exact q.ne (b.symm.trans v)
  | fork q _ => exact q.ordinary (inl t) rfl rfl

theorem crossing {n : Fin (k+1)} {x y : I ⊕ I} (b : stage w x y = n)
    (v : term w n i j (inr x) (inr y) ≠ 0) : stage w i j = n := by
  have u := shift_block w n.val (Nat.le_of_lt_succ n.isLt)
  have f := left_ne_zero_of_mul v
  have g := right_ne_zero_of_mul (right_ne_zero_of_mul v)
  exact agree_meet w b (u f) (u g)

theorem same_term (i j x y : I ⊕ I) :
    term w (stage w x y) i j (inr x) (inr y) =
      term w (stage w i j) i j (inr x) (inr y) := by
  by_cases v : stage w x y = stage w i j
  · rw [v]
  have u := shift_block w (stage w i j) (Nat.le_of_lt_succ (stage w i j).isLt)
  have e : term w (stage w x y) i j (inr x) (inr y) = 0 := by
    by_contra h
    exact v (crossing w rfl h).symm
  rw [e,eq_comm]
  by_contra h
  have f := left_ne_zero_of_mul h
  have g := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  exact v (agree_meet w rfl (u f).symm (u g).symm)

theorem gathered (p : Alt S.mat) (i j : I ⊕ I) :
    (∑ x : I ⊕ I, ∑ y : I ⊕ I, term w (stage w x y) i j (inr x) (inr y)) =
      transformed w 0 (inr i) (inr j) := by
  let n := stage w i j
  have l : n.val ≤ k := Nat.le_of_lt_succ n.isLt
  have h := open_shift w n.val i j
  rw [restored w p] at h
  simp only [same_term w i j]
  refine Eq.trans ?_ h
  simp [Fintype.sum_sum_type,term,no_term w n.val l,n]

end
end FastLDMI.Harvest
