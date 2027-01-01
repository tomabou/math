import FastLDMI.DTree.Dormant

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # A principal pivot on the active coordinates suffices -/

variable {v : Signals g K} {d : Finset I} {j : I} {y : Axes T I → K}

theorem clip_solution (u : Quiet a v d) (t : Alt E) (q : Alt B)
    (m : IsUnit (table a v E F B).det)
    {k : Axes T I} (k₀ : k ∈ window T d) :
    let x := ((table a v E F B)⁻¹).col k
    (∀ j ∉ d, x (hub T j) = 0) ∧ ∀ i ∈ window T d,
      (table a v E F B *ᵥ clip d x) i = Star.unitVec K k i := by
  intro x
  have e : table a v E F B *ᵥ x = Star.unitVec K k := solve_column m k
  have z : ∀ j ∉ d, x (hub T j) = 0 := by
    intro j n
    have b : arm T j ≠ k := by
      intro y
      exact n ((arm_mem d j).mp (y.symm ▸ k₀))
    rw [← dormant_mv u n E F B x,e]
    simp [b]
  exact ⟨z,fun i v => (null_on u t q F z v).trans (congrFun e i)⟩

theorem clip_regular (u : Quiet a v d) (t : Alt E) (q : Alt B)
    (m : IsUnit (table a v E F B).det) :
    Reg (table a v E F B) (window T d) := by
  intro z nz k
  by_cases h : k ∈ window T d
  · let x := clip d (((table a v E F B)⁻¹).col k)
    have o := (table_alt _ _ t q F).orth_zero (clip_supp d (((table a v E F B)⁻¹).col k)) nz.2
    have c : z ⬝ᵥ Star.unitVec K k = z ⬝ᵥ (table a v E F B *ᵥ x) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases n : i ∈ window T d
      · rw [← (clip_solution u t q m h).2 i n]
      rw [nz.1 i n,zero_mul,zero_mul]
    rw [Star.dot_unit] at c
    exact c.trans o
  exact nz.1 _ h

theorem clip_unit (u : Quiet a v d) (t : Alt E) (q : Alt B)
    (m : Reg (table a v E F B) (window T d)) :
    IsUnit (table a v E F B).det := by
  apply unit_iff.mpr
  intro y w
  have z (j : I) (n : j ∉ d) : y (hub T j) = 0 := by
    rw [← dormant_mv u n E F B y,w]; rfl
  have p := m _ ⟨clip_supp d y,fun i n => (null_on u t q F z n).trans (congrFun w i)⟩
  have r (i : Axes T I) (n : i ∈ window T d) : y i = 0 := by
    simpa only [clip,if_pos n] using p i
  funext i
  by_cases m : i ∈ window T d
  · exact r i m
  obtain ⟨j,n,rfl|rfl⟩ := outside m
  · exact z _ n
  have y₀ : (table a v E F B *ᵥ y) (hub T j) = -(y (arm T j)) := by
    rw [mulVec,dotProduct,sum_eq_single (arm T j)]
    · rw [(table_alt _ _ t q F).skew,dormant_row u n,if_pos rfl,neg_mul,one_mul]
    · intro k _ e
      by_cases h : k ∈ window T d
      · rw [r _ h,mul_zero]
      obtain ⟨l,b,rfl|rfl⟩ := outside h
      · rw [z _ b,mul_zero]
      have x : hub T j ≠ hub T l := fun h => e (by
        simp [hub] at h; subst l; rfl)
      rw [(table_alt _ _ t q F).skew,dormant_row u b,if_neg x,neg_zero,zero_mul]
    simp
  rw [w,Pi.zero_apply,eq_comm,neg_eq_zero] at y₀
  exact y₀

theorem question_clip {j : I}
    (u : Quiet a v d) (F : Matrix T V K)
    (z : ∀ j ∉ d, y (hub T j) = 0) :
    question a v E F B j (clip d y) = question a v E F B j y := by
  ext i
  refine sum_congr rfl fun k _ => ?_
  by_cases n : k ∈ window T d
  · rw [clip,if_pos n]
  rw [clip,if_neg n,mul_zero]
  obtain ⟨l,b,rfl|rfl⟩ := outside n
  · rw [z l b,mul_zero]
  simp [arm,Channel.liftSignal,Channel.pair,Channel.bump,
    Channel.pinAt,u l b,Channel.dir_atom_eq]


end
end FastLDMI.DTree
