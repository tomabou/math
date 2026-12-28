import GMP.Locality.Attain
import GMP.Locality.Inputs

/-!
# Minimum support measured on the original array

Encoding a set of endpoint slots by their addresses preserves its
cardinality. The inverse map ignores out-of-range positions.
The minimum is therefore the same on the two representations.
-/

namespace GMP.Execution.Locality

open Finset Joining

variable {n m q k : ℕ} {G : Instance (Fin n) (Fin m)} {J : Finset (Fin m)}

/-- The witness uses only valid addresses. The lower bound allows
arbitrary finite subsets of the natural numbers. -/
def PinSize (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) (k : ℕ) : Prop :=
  (∃ s, s ⊆ range (4*m) ∧ Pins G J s ∧ s.card = k) ∧
    ∀ s, Pins G J s → k ≤ s.card

theorem covered_image (I : Finset (Endpoint (Fin m))) :
    covered address (I.image address) = I := by
  ext p
  rw [covered,mem_filter]
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h.2
    exact (address_injective eq) ▸ hj
  intro hp
  exact ⟨mem_univ _,mem_image_of_mem _ hp⟩

theorem pins_image (I : Finset (Endpoint (Fin m))) :
    Pins G J (I.image address) ↔ Certifies I G.edge J := by
  rw [pins_iff,covered_image]

theorem pin_size_iff : PinSize G J k ↔ CertificateSize G J k := by
  constructor
  · rintro ⟨⟨s,_,h,sz⟩,least⟩
    have cert := pins_iff.mp h
    have pay (I) (hi : Certifies I G.edge J) : k ≤ I.card := by
      have paid := least _ ((pins_image I).mpr hi)
      rw [card_image_of_injective _ address_injective] at paid
      exact paid
    exact ⟨⟨_,cert,le_antisymm ((covered_size address_injective s).trans_eq sz) (pay _ cert)⟩,pay⟩
  rintro ⟨⟨I,h,sz⟩,least⟩
  refine ⟨⟨_,?_,(pins_image I).mpr h,?_⟩,?_⟩
  · intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (address_lt p)
  · rw [card_image_of_injective _ address_injective,sz]
  intro s hs
  exact (least _ (pins_iff.mp hs)).trans (covered_size address_injective s)

/-- In the parallel-edge family all original array entries are
forced. This holds even if the maximum has size zero. -/
theorem Extreme.range_subset (small : q ≤ m) (room : 2*q+3 ≤ n) {s : Finset ℕ}
    (h : Pins (Extreme.graph m room) (Extreme.first m q) s) :
    range (4*m) ⊆ s := by
  have all := Extreme.all_slots small room (pins_iff.mp h)
  intro j hj
  obtain ⟨p,rfl⟩ := address_of_lt (mem_range.mp hj)
  exact (mem_filter.mp (show p ∈ covered address s by rw [all]; exact mem_univ _)).2

theorem attain_array (small : q ≤ m) :
    ∃ G H : Instance (Fin (3*m+3)) (Fin m), ∃ J : Finset (Fin m), J.card = q ∧
      G.Maximum J ∧ H.Maximum J ∧ PinSize G J (2*m + 2*q) ∧ PinSize H J (4*m) := by
  obtain ⟨A,B,K,c,ma,mb,lo,hi⟩ := attain small
  exact ⟨A,B,K,c,ma,mb,pin_size_iff.mpr lo,pin_size_iff.mpr hi⟩

theorem attain_zero (m : ℕ) :
    ∃ G H : Instance (Fin (3*m+3)) (Fin m),
      G.Maximum ∅ ∧ H.Maximum ∅ ∧ PinSize G ∅ (2*m) ∧ PinSize H ∅ (4*m) := by
  obtain ⟨A,B,K,c,ma,mb,lo,hi⟩ := attain_array (Nat.zero_le m)
  have empty := card_eq_zero.mp c
  subst K
  exact ⟨A,B,ma,mb,lo,hi⟩

theorem attain_all (m : ℕ) :
    ∃ G : Instance (Fin (3*m+3)) (Fin m),
      G.Maximum univ ∧ PinSize G univ (4*m) := by
  obtain ⟨_,B,K,c,_,mb,_,hi⟩ := attain_array (le_refl m)
  have all : K = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [c])
  subst K
  exact ⟨B,mb,hi⟩

end GMP.Execution.Locality
