import FastLDMI.HI.Prepared

/-!
# A principal pivot followed by deletion

Rows and columns of deleted positions are zeroed. The sparse
implementation uses the final fixed-entry lemma.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {U K : Type} [DecidableEq U] [Field K]
    {A : Mat U K} {b r i j : U}

def survives (b r i : U) := i ≠ b ∧ i ≠ r
instance (b r i : U) : Decidable (survives b r i) := by unfold survives; infer_instance

def strip (A : Mat U K) (b r : U) : Mat U K := fun i j =>
  if survives b r i ∧ survives b r j then pivot A b r i j else 0

namespace strip

theorem alt (a : Alt A) (b r : U) : Alt (strip A b r) := by
  have m := a.pivot b r
  constructor
  · intro i; simp [strip,m.diag]
  intro i j
  by_cases hi : survives b r i <;> by_cases hj : survives b r j <;>
    simp [strip,hi,hj,m.skew i j]

theorem first (e : Edge (strip A b r) i j) : survives b r i ∧ survives b r j :=
  by_contra fun no => e (if_neg no)

theorem formula (a : Alt A) (x : survives b r i) (y : survives b r j) :
    strip A b r i j = A i j + (A r i * A b j - A b i * A r j) / A b r := by
  rw [strip,if_pos ⟨x,y⟩,pivot_old a x.1 x.2 y.1 y.2]

theorem fixed (a : Alt A) (x : survives b r i) (y : survives b r j)
    (p : A r i = 0 ∨ A b j = 0) (q : A b i = 0 ∨ A r j = 0) :
    strip A b r i j = A i j := by
  rw [formula a x y,mul_eq_zero.mpr p,mul_eq_zero.mpr q]
  simp

theorem path (a : Alt A) (e : Edge (strip A b r) i j) :
    Edge A i j ∨ Edge A i b ∧ Edge A r j ∨ Edge A i r ∧ Edge A b j := by
  by_contra! n
  apply e
  obtain ⟨x,y⟩ := first e
  rw [fixed a x y]
  · exact not_ne_iff.mp n.1
  · by_cases m : Edge A r i
    · exact .inr (not_ne_iff.mp (n.2.2 (a.flip m)))
    exact .inl (not_ne_iff.mp m)
  · by_cases m : Edge A b i
    · exact .inr (not_ne_iff.mp (n.2.1 (a.flip m)))
    exact .inl (not_ne_iff.mp m)

theorem reg [Fintype U] (a : Alt A) (e : Edge A b r) (s : Finset U)
    (hb : b ∉ s) (hr : r ∉ s) :
    Reg (strip A b r) s ↔ Reg A (insert b (insert r s)) := by
  have eq : ({b,r} : Finset U) ∆ s = insert b (insert r s) := by ext; grind
  rw [← eq,← (pivot_correct a e).reg a (a.pivot _ _)]
  exact reg_congr fun _ hi _ hj => if_pos ⟨⟨ne_of_mem_of_not_mem hi hb,ne_of_mem_of_not_mem hi hr⟩,
    ⟨ne_of_mem_of_not_mem hj hb,ne_of_mem_of_not_mem hj hr⟩⟩

end strip

variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    {M : Mat (Axes T I) K} {B : Mat (V T I R) K} {a : Finset R} {k : R}

theorem Same.strip (s : Same M B a) (m : k ∈ a) (e : Edge B (tip k) (bud k)) :
    Same M (HI.strip B (bud k) (tip k)) (a.erase k) := by
  refine ⟨strip.alt s.alt _ _,fun t d => ?_⟩
  rw [strip.reg s.alt (s.alt.flip e) _ (by simp) (by simp),← slots_insert,
    insert_erase m,s.reg]

end FastLDMI.HI
