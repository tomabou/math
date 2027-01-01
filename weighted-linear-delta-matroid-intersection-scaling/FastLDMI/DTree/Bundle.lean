import FastLDMI.DTree.Leg

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The alternating table for all child responses -/

abbrev Signals (g : V → I) (K : Type) := ∀ i, Part g i → K

def pin (a : Heads g) (v : Signals g K) : Matrix V (I ⊕ I) K :=
  (Matrix.of (Sum.elim
    (fun i => loneV g i (Star.unitVec K (a i)))
    (fun i => loneV g i (away (a i) (v i)))))ᵀ

def hinge (a : Heads g) (v : Signals g K) : Matrix (I ⊕ I) (I ⊕ I) K :=
  let D := Matrix.diagonal (fun i => v i (a i))
  Matrix.fromBlocks 0 D (-D) 0

def table (a : Heads g) (v : Signals g K) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) : Matrix (Axes T I) (Axes T I) K :=
  let U := pin a v
  Matrix.fromBlocks E (F * U) (-(F * U)ᵀ) (-(Uᵀ * B * U) - hinge a v)

variable {v : Signals g K} {s : I ⊕ I → K} {x : H V → K}

omit [Fintype V] in
theorem pin_cell (a : Heads g) (v : Signals g K) (s : I ⊕ I → K) (j : V) :
    (pin a v *ᵥ s) j = expand (a (g j)) (v (g j)) (s (inl (g j))) (s (inr (g j))) ⟨j,rfl⟩ := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type,sum_eq_single (g j)]
  · rw [sum_eq_single (g j)]
    · simp [pin,loneV,expand,mul_comm]
    · intro i _ n; simp [pin,loneV,Ne.symm n]
    · simp
  · intro i _ n; simp [pin,loneV,Ne.symm n]
  · simp

omit [Fintype V] in
theorem pin_at (a : Heads g) (v : Signals g K) (s : I ⊕ I → K) (i : I) :
    atV g i (pin a v *ᵥ s) = expand (a i) (v i) (s (inl i)) (s (inr i)) := by
  ext ⟨j,e⟩; subst i
  exact pin_cell a v s j

theorem pin_legs : (pos x = pin a v *ᵥ s ∧ (pin a v)ᵀ *ᵥ mom x = hinge a v *ᵥ s) ↔
    ∀ i, Leg (a i) (v i) (s (inl i)) (s (inr i)) (atH g i x) := by
  have e (i : I) : ((pin a v)ᵀ *ᵥ mom x) (inl i) = mom (atH g i x) (a i) :=
    (dot_lone g i (Star.unitVec K (a i)) (mom x)).trans (Star.unit_dot ..)
  have f (i : I) : ((pin a v)ᵀ *ᵥ mom x) (inr i) =
      away (a i) (v i) ⬝ᵥ mom (atH g i x) := dot_lone ..
  have u (i : I) : (hinge a v *ᵥ s) (inl i) = v i (a i) * s (inr i) := by
    simp [hinge,fromBlocks_mulVec,mulVec_diagonal]
  have w (i : I) : (hinge a v *ᵥ s) (inr i) = -(v i (a i) * s (inl i)) := by
    simp [hinge,fromBlocks_mulVec,mulVec_diagonal]
  constructor
  · rintro ⟨p,m⟩ i
    refine ⟨?_,by rw [← e,m,u],by rw [← f,m,w]⟩
    change atV g i (pos x) = _
    rw [p,pin_at]
  intro l
  refine ⟨eqV g (fun i => by rw [pin_at]; exact (l i).position),?_⟩
  funext i
  cases i with
  | inl i => rw [e,u]; exact (l i).up
  | inr i => rw [f,w]; exact (l i).down

structure Lines (a : Heads g) (v : Signals g K) (P : Family g K) : Prop where
  plane : ∀ i, Plane (P i)
  ray : ∀ i, Ray (a i) (v i) (P i)

namespace Lines
variable (l : Lines a v P)
include l

theorem on : On (direct g P) x ↔
    ∃ s, pos x = pin a v *ᵥ s ∧ (pin a v)ᵀ *ᵥ mom x = hinge a v *ᵥ s := by
  rw [on_iff]
  constructor
  · intro p
    choose u w k using (fun i => Leg.exists_leg (l.plane i) (l.ray i) (p i))
    exact ⟨Sum.elim u w,pin_legs.mpr k⟩
  rintro ⟨s,e⟩ i
  exact (pin_legs.mp e i).on (l.plane _) (l.ray _)

theorem zero (h : pos x = pin a v *ᵥ s) (e : (pin a v)ᵀ *ᵥ mom x = hinge a v *ᵥ s)
    (w : x = 0) : s = 0 := by
  subst x
  have k (i : I) := (pin_legs.mp ⟨h,e⟩ i).zero (l.ray i).ne rfl
  funext i
  cases i with
  | inl i => exact (k i).1
  | inr i => exact (k i).2

end Lines

end
end FastLDMI.DTree
