import GMP.Locality.Positions

/-!
# Certifying a mask by a subset of the original endpoint array

For a graph G, an optimal set J and a collection of scalar addresses s,
the predicate Pins tests all valid changes outside s.  The characterization
uses only the old graph and the edges with both ends fixed.
-/

namespace GMP.Execution.Locality

open Finset Joining Endpoints

variable {n m : ℕ} {G H : Instance (Fin n) (Fin m)}
  {J : Finset (Fin m)} {s : Finset ℕ}

theorem cell (G : Instance (Fin n) (Fin m)) (p : Endpoint (Fin m)) :
    (GMP.encode G).2[address p]? = some (value G.edge p).val := by
  have ix := (address_lt p).trans_eq (encode_valid G).1.symm
  rw [Array.getElem?_eq_getElem ix, ← Reduction.ArrayCode.load_eq ix]
  rcases p with ⟨⟨i,b⟩,c⟩
  cases b <;> cases c
  · exact congrArg some (Reduction.ArrayCode.encode_at G i (show 0 < 4 by decide))
  · exact congrArg some (Reduction.ArrayCode.encode_at G i (show 1 < 4 by decide))
  · exact congrArg some (Reduction.ArrayCode.encode_at G i (show 2 < 4 by decide))
  · exact congrArg some (Reduction.ArrayCode.encode_at G i (show 3 < 4 by decide))

theorem agree_iff :
    (∀ j ∈ s, (GMP.encode G).2[j]? = (GMP.encode H).2[j]?) ↔
    Holds (covered address s) G.edge H.edge := by
  constructor
  · intro agree
    have pair (p : Endpoint (Fin m)) (hp : p ∈ covered address s) :
        value G.edge p = value H.edge p := by
      have same := agree _ (mem_filter.mp hp).2
      rw [cell, cell] at same
      exact Fin.ext (Option.some.inj same)
    exact fun i => ⟨pair (i,false), pair (i,true)⟩
  · intro keep j hj
    by_cases inRange : j < 4*m
    · obtain ⟨p,rfl⟩ := address_of_lt inRange
      have hp : p ∈ covered address s := mem_filter.mpr ⟨mem_univ _,hj⟩
      have same : value G.edge p = value H.edge p := by
        rcases p with ⟨i,b⟩
        cases b
        · exact (keep i).1 hp
        · exact (keep i).2 hp
      rw [cell, cell, same]
    have bound := le_of_not_gt inRange
    rw [Array.getElem?_eq_none ((encode_valid G).1.trans_le bound),
      Array.getElem?_eq_none ((encode_valid H).1.trans_le bound)]

def Pins (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) (s : Finset ℕ) : Prop :=
  ∀ H : Instance (Fin n) (Fin m),
    (∀ i ∈ s, (GMP.encode G).2[i]? = (GMP.encode H).2[i]?) → H.Maximum J

theorem pins_iff :
    Pins G J s ↔ Certifies (covered address s) G.edge J := by
  constructor
  · intro h f agree
    exact h ⟨f⟩ ((agree_iff (H := ⟨f⟩)).mpr agree)
  · intro h H agree
    exact h H.edge (agree_iff.mp agree)

/-- The test in terms of fully specified edges. -/
theorem pins_criterion :
    Pins G J s ↔ G.Feasible J ∧
      Instance.positions J ⊆ fixed (covered address s) (Instance.positions J) ∧
      (2*J.card+3 ≤ n → ∀ K : Finset (Fin m), K.card = J.card+1 →
        ¬ G.Forest (fixed (covered address s) (Instance.positions K))) := by
  rw [pins_iff, characterize]
  unfold Blocks
  rw [Fintype.card_fin]
  rfl

/-- The two regimes of the lower bound, in scalar endpoint positions. -/
def required (n m q : ℕ) : ℕ := if 2*q+3 ≤ n then 2*m+2*q else 4*q

theorem Pins.bound (h : Pins G J s) : required n m J.card ≤ s.card := by
  have cert := pins_iff.mp h
  have upper := covered_size address_injective (L := Fin m) s
  unfold required
  split
  · rename_i room
    have left := cert.lower (by rw [Fintype.card_fin]; exact room)
    rw [Fintype.card_fin] at left
    exact left.trans upper
  · exact cert.four.trans upper

end GMP.Execution.Locality
