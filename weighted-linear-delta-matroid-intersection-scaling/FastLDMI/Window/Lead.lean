import FastLDMI.Window.Rank

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {I J V K : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] [Field K]
  {r : I → ℕ} {q : J → ℕ} {a : I} {b : J} {n m : ℕ} {x : I → K} {y : J → K}
  {p : I → J} {C : J → I → K}

/-!
# The first nonzero entry of every linear test on a prefix

The source is treated as a distinguished initial rank. A whole
coordinate range can be skipped when its earliest contact and the
rank transition are already known.
-/

def Present (r : I → ℕ) (n : ℕ) (a : I) := 0 < r a ∧ r a ≤ n
def Touch (r : I → ℕ) (n : ℕ) (x : I → K) (a : I) := Present r n a ∧ x a ≠ 0

structure Lead (r : I → ℕ) (n : ℕ) (x : I → K) (a : I) : Prop where
  contact : Touch r n x a
  early : ∀ j, Touch r n x j → r a ≤ r j

structure Rise (r : I → ℕ) (q : J → ℕ) (n m : ℕ) (p : I → J)
    (C : J → I → K) : Prop where
  live : ∀ i, Present r n i → Present q m (p i)
  inc : ∀ i j, Present r n i → Present r n j → r i ≤ r j → q (p i) ≤ q (p j)
  first : ∀ i, Present r n i → Lead q m (fun j => C j i) (p i)
  valid : ∀ j, Present q m j → ∀ i, C j i ≠ 0 → Present r n i ∧ q (p i) ≤ q j
  lower : ∀ i, Present r n i → ∀ h, C (p i) h ≠ 0 → h = i ∨ r h < r i

def Transport (q : J → ℕ) (m : ℕ) (C : J → I → K) (x : I → K) (y : J → K) :=
  ∀ t, Present q m t → y t = ∑ i, C t i * x i

namespace Rise
variable (R : Rise r q n m p C) (T : Transport q m C x y)
include R T

omit [Fintype J] in
theorem recall (h : Touch q m y b) : ∃ i, Touch r n x i ∧ q (p i) ≤ q b := by
  obtain ⟨i,u⟩ : ∃ i, C b i * x i ≠ 0 := by
    by_contra! z
    exact h.2 ((T b h.1).trans (sum_eq_zero fun i _ => z i))
  obtain ⟨t,v⟩ := mul_ne_zero_iff.mp u
  have e := R.valid b h.1 _ t
  exact ⟨i,⟨e.1,v⟩,e.2⟩

omit [Fintype J] in
theorem lead (h : Lead r n x a) : Lead q m y (p a) := by
  have k := R.live a h.contact.1
  refine ⟨⟨k,?_⟩,?_⟩
  · rw [T _ k,sum_eq_single a]
    · exact mul_ne_zero (R.first a h.contact.1).contact.2 h.contact.2
    · intro i _ ne
      by_contra e
      obtain ⟨z,b⟩ := mul_ne_zero_iff.mp e
      exact ((R.lower a h.contact.1 _ z).resolve_left ne).not_ge
        (h.early _ ⟨(R.valid _ k _ z).1,b⟩)
    simp
  · intro j e
    obtain ⟨i,g,l⟩ := R.recall T e
    exact (R.inc _ _ h.contact.1 g.1 (h.early _ g)).trans l

end Rise

end
end FastLDMI.Gliding
