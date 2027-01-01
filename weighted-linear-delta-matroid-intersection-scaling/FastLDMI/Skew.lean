import LDMI.Det
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option

/-!
# A single extra private coordinate for skew inputs

This file proves the regularity assertion behind BS1 and BS2 in `binary-skew.md`.
A rank-one perturbation of an alternating form is nonsingular on a set exactly
when the form is nonsingular on that set or its one-point border is nonsingular
on the enlarged set. The proof uses the two kernel equations, over any field.
For a skew matrix, entrywise squaring in characteristic two (the identity
otherwise) supplies the needed rank-one perturbation. No square root is used.
-/

namespace FastLDMI
open LDMI Finset

variable {K V : Type} [Field K]

/-- Skewness alone admits a nonzero diagonal in characteristic two. -/
def Skew (A : Mat V K) : Prop := ∀ i j, A i j = -A j i

namespace Skew

def border (L : Mat V K) (d : V → K) : Mat (Option V) K
  | none, none => 0
  | none, some i => -d i
  | some i, none => d i
  | some i, some j => L i j

def update (L : Mat V K) (d : V → K) : Mat V K :=
  fun i j => L i j + d i * d j

theorem alt_border {L : Mat V K} (h : Alt L) (d : V → K) : Alt (border L d) := by
  constructor
  · rintro (_ | i) <;> simp [border, h.diag]
  · rintro (_ | i) (_ | j) <;> simp [border]
    exact h.skew i j

section Nullspace
variable [Fintype V] {L : Mat V K} {s : Finset V} {d v x : V → K}

def eval (d v : V → K) := ∑ i, d i * v i

theorem mv_update (L : Mat V K) (d v : V → K) (i : V) :
    mv (update L d) v i = mv L v i + d i * eval d v := by
  simp only [mv, update, add_mul, Finset.sum_add_distrib, mul_assoc,
    eval, Finset.mul_sum]

private theorem eval_zero_of_null (a : Alt L) (h : Null (update L d) s v) :
    eval d v = 0 := by
  have e : ∑ i, v i * mv (update L d) v i = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · rw [h.2 i hi, mul_zero]
    · rw [h.1 i hi, zero_mul]
  simp only [mv_update, mul_add, Finset.sum_add_distrib, a.quad, zero_add,
    ← mul_assoc, ← Finset.sum_mul] at e
  have u : ∑ i, v i * d i = eval d v :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [u] at e
  exact (mul_eq_zero.mp e).elim id id

theorem null_update_iff (a : Alt L) :
    Null (update L d) s v ↔ Null L s v ∧ eval d v = 0 := by
  constructor
  · intro h
    have e := eval_zero_of_null a h
    refine ⟨⟨h.1, fun i hi => ?_⟩, e⟩
    simpa only [mv_update, e, mul_zero, add_zero] using h.2 i hi
  · rintro ⟨h, e⟩
    exact ⟨h.1, fun i hi => by rw [mv_update, e, mul_zero, add_zero, h.2 i hi]⟩

private theorem sum_option (f : Option V → K) :
    ∑ j, f j = f none + ∑ i, f (some i) := by
  have e : (univ : Finset (Option V)) = Finset.insertNone (univ : Finset V) := by
    ext j
    cases j <;> simp
  rw [e, sum_insertNone]

theorem null_border_iff (w : Option V → K) :
    Null (border L d) s.insertNone w ↔
      Supp s (fun i => w (some i)) ∧ eval d (fun i => w (some i)) = 0 ∧
      ∀ i ∈ s, d i * w none + mv L (fun j => w (some j)) i = 0 := by
  have h0 : mv (border L d) w none = - eval d (fun i => w (some i)) := by
    rw [mv, sum_option]
    simp only [border, zero_mul, zero_add, neg_mul, sum_neg_distrib, eval]
  have hi : ∀ i, mv (border L d) w (some i) =
      d i * w none + mv L (fun j => w (some j)) i := by
    intro i
    rw [mv, sum_option]
    rfl
  simp only [Null, Supp, Option.forall, none_mem_insertNone, not_true,
    IsEmpty.forall_iff, some_mem_insertNone, true_and, forall_const, h0,
    neg_eq_zero, hi]

/-- The extra point is needed precisely when the original alternating block
has nontrivial kernel and the rank-one correction removes that kernel. -/
theorem reg_update_iff (a : Alt L) :
    Reg (update L d) s ↔ Reg L s ∨ Reg (border L d) s.insertNone := by
  constructor
  · intro h
    by_cases r : Reg L s
    · exact Or.inl r
    right
    unfold Reg at r
    push Not at r
    obtain ⟨v, hv, i, hvi⟩ := r
    have nz : eval d v ≠ 0 := by
      intro z
      exact hvi (h v ((null_update_iff a).mpr ⟨hv, z⟩) i)
    intro w hw
    obtain ⟨sw, ew, rows⟩ := (null_border_iff w).mp hw
    let x := fun j => w (some j)
    have orth : ∑ j, v j * mv L x j = 0 := a.orth_zero sw hv.2
    have ez : eval d v * w none + ∑ j, v j * mv L x j = 0 := by
      rw [eval, sum_mul, ← sum_add_distrib]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ s
      · rw [mul_comm (d j) (v j), mul_assoc, ← mul_add, rows j hj, mul_zero]
      · rw [hv.1 j hj, mul_zero, zero_mul, zero_mul, add_zero]
    rw [orth, add_zero] at ez
    have en := (mul_eq_zero.mp ez).resolve_left nz
    have hx : Null L s x := by
      refine ⟨sw, fun j hj => ?_⟩
      simpa only [en, mul_zero, zero_add] using rows j hj
    rintro (_ | j)
    · exact en
    · exact h x ((null_update_iff a).mpr ⟨hx, ew⟩) j
  · intro r v hv i
    obtain ⟨h, z⟩ := (null_update_iff a).mp hv
    rcases r with r | r
    · exact r v h i
    let w : Option V → K := fun j => j.elim 0 v
    have hw : Null (border L d) s.insertNone w := by
      apply (null_border_iff w).mpr
      refine ⟨h.1, z, fun j hj => ?_⟩
      change d j * 0 + mv L v j = 0
      rw [mul_zero, zero_add, h.2 j hj]
    exact r w hw (some i)

end Nullspace

section Scalar
variable [DecidableEq K]

/-- Field endomorphism computed by one zero test and at most one product. -/
def scalar (K : Type) [Field K] [DecidableEq K] : K →+* K where
  toFun x := if (1 : K) + 1 = 0 then x * x else x
  map_zero' := by simp
  map_one' := by simp
  map_add' := by
    intro x y
    split
    next h =>
      have u : x*y + y*x = 0 := by
        rw [mul_comm y x, ← two_mul, show (2:K) = 0 from by rw [one_add_one_eq_two] at h; exact h,
          zero_mul]
      rw [add_mul, mul_add, mul_add, ← add_assoc, add_assoc (x*x), u, add_zero]
    rfl
  map_mul' := by
    intro x y
    split
    · ac_rfl
    rfl

def diagonal (A : Mat V K) := fun i => A i i

def base (A : Mat V K) : Mat V K :=
  fun i j => scalar K (A i j) - A i i * A j j

def lift (A : Mat V K) : Mat (Option V) K := border (base A) (diagonal A)

variable {A : Mat V K}

omit [DecidableEq K] in
private theorem diagonal_zero (h : Skew A) (hc : (1 : K) + 1 ≠ 0) (i : V) :
    A i i = 0 := by
  have e : (1 + 1) * A i i = 0 := by
    rw [add_mul, one_mul, ← eq_neg_iff_add_eq_zero]
    exact h i i
  exact (mul_eq_zero.mp e).resolve_left hc

theorem alt_base (h : Skew A) : Alt (base A) := by
  constructor
  · intro i
    by_cases hc : (1 : K) + 1 = 0
    · simp [base, scalar, hc]
    · simp [base, h.diagonal_zero hc i]
  · intro i j
    have m : A i i * A j j = -(A j j * A i i) := by
      conv => lhs; lhs; rw [h i i]
      rw [neg_mul, mul_comm]
    unfold base
    rw [m, h i j, map_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

theorem alt_lift (h : Skew A) : Alt (lift A) :=
  alt_border h.alt_base (diagonal A)

variable [Fintype V] [DecidableEq V]

theorem reg_scalar (A : Mat V K) (s : Finset V) :
    Reg (update (base A) (diagonal A)) s ↔ Reg A s := by
  have e : principal (update (base A) (diagonal A)) s =
      (scalar K).mapMatrix (principal A s) := by
    ext i j
    exact sub_add_cancel _ _
  rw [reg_det, reg_det, e, ← RingHom.map_det]
  exact (map_ne_zero_iff (scalar K) (scalar K).injective)

/-- Nonsingularity in the original representation is exactly the existence of
a nonsingular selection in the new representation after forgetting the border. -/
theorem regular (h : Skew A) (s : Finset V) :
    Reg A s ↔ Reg (lift A) (s.image some) ∨ Reg (lift A) s.insertNone := by
  have e : Reg (lift A) (s.image some) ↔ Reg (base A) s :=
    reg_image (j := some) (Option.some_injective V) fun _ _ _ _ => rfl
  rw [e, ← reg_scalar, reg_update_iff h.alt_base]
  rfl

/-- The new bit is a witness only. Existing answers on the old coordinates
are preserved in both directions, including the empty principal minor. -/
theorem regular_iff (h : Skew A) (s : Finset V) :
    Reg A s ↔ ∃ t : Finset (Option V), t.eraseNone = s ∧ Reg (lift A) t := by
  rw [h.regular]
  constructor
  · rintro (r | r)
    · exact ⟨_, eraseNone_image_some _, r⟩
    · exact ⟨_, by ext; simp, r⟩
  · rintro ⟨t, rfl, r⟩
    by_cases ht : none ∈ t
    · right
      rwa [show insertNone (eraseNone t) = t by ext a; cases a <;> simp [ht]]
    · left
      rwa [show (eraseNone t).image some = t by ext a; cases a <;> simp [ht]]

end Scalar
end Skew
end FastLDMI
