import FastLDMI.Motion.Unpack

/-!
# Separation of the artificial pairs

When a two-terminal exchange is impossible the generic momentum
of each artificial arm is zero. Every first variation there is zero
as well. Hence no artificial pair joins a real group during the scan.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {a i j : V}

def Stopped (m : V → V) (B : Matrix V V K) (t : Finset V) :=
  ∀ i, ¬Pivotable m B t i

theorem momentum {F : Type} [Field F] (m : V → V) (t : Finset V)
    {a : V} (g : a ∈ t) (z y : H V → F) :
    (pencil (head m t) z *ᵥ y) (inr a) = z (inl a) * -y (inl a) := by
  rw [pencil_vec,Finset.sum_apply,sum_eq_single (inl a)]
  · simp [J_vec,head,g]
  · rintro (i|i) _ n
    · have d : a ≠ i := fun e => n (congrArg Sum.inl e.symm)
      rw [J_vec]
      by_cases b : i ∈ t <;> simp [head,b,d]
    simp [J_vec,head]
  · simp

namespace Base
open Star.Generic
noncomputable section
variable (u : Base m B t) (w : Stopped m B t) {p q : H V} {s : State (H V) K}
include u w

theorem absent (a : V) : u.proper.system.w (inr a) = 0 := by
  by_contra n
  apply w a
  apply pass_pivot
  have f := Generic.pass_iff u.proper.fix u.proper.alt (problem m B t).c
    (unitVec K (inr a))
  apply f.mpr
  rw [vec_unit,unit_dot]
  exact n

theorem silent (g : a ∈ t) : u.proper.system.y (inl a) = 0 := by
  have b := u.absent w a
  rw [System.w_vec] at b
  let S := u.proper.system
  change (pencil (head m t) S.z *ᵥ S.y) (inr a) = 0 at b
  rw [momentum _ _ g] at b
  exact neg_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (X_ne_zero K _))

theorem no_bond (x : head m t p = inr a) (q : H V) : u.proper.system.bond p q = 0 := by
  let S := u.proper.system
  rw [System.bond_eq]
  cases p with
  | inl i =>
    have g : i ∈ t := by by_contra n; simp [head,n] at x
    have h := u.silent w g
    rw [System.vanish u.proper.deriv h,h,zero_mul,mul_zero,sub_zero]
  | inr i =>
    change _ * S.y (inr i) - (S.P *ᵥ S.r q) (inr i) * S.y (inr i) = 0
    exact sub_self _

theorem separate (e : u.proper.system.Near p q) :
    head m t p = inr a → head m t q = inr a := by
  induction e with
  | @star i j x =>
    change head m t i = head m t j at x
    rw [x]; exact id
  | link e => exact fun z => (e (u.no_bond w z _)).elim
  | trans _ _ f h => exact h ∘ f

theorem real (x : s.Valid u.proper.model) (g : i ∉ t) :
    ∃ j ∉ t, s.tag (inl i) = inl j := by
  have b (a) := u.separate w (a := a) (p := s.tag (inl i)) (q := inl i)
    (System.Near.symm (x.key _))
  have f (a) : head m t (s.tag (inl i)) ≠ inr a :=
    fun y => by simpa [head,g] using b (a := a) y
  cases r : s.tag (inl i) with
  | inl j =>
    refine ⟨j,fun d => f j ?_,rfl⟩
    simp [r,head,d]
  | inr j => exact (f j (by rw [r]; rfl)).elim

end
end Base
end FastLDMI.Motion
