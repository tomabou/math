import FastLDMI.Arms.DNS.Factor
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Orientation and domain invariants of a split -/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}


structure Layout (d : Axis V) (h : V → V) (B : Matrix V V K) (s : Finset V)
    (t : Finset V) (m : List V × List V) : Prop where
  first : order d m.1.toFinset = m.1
  second : order d m.2.toFinset = m.2
  side : Side h B s m.1.toFinset
  rest : m.2.toFinset = s \ m.1.toFinset
  size : m.1.toFinset.card ≤ m.2.toFinset.card
  smaller : m.1.toFinset.card = light s t

theorem layout (z : Alt B) (w : Whole h s) (d : Axis V) (p : Side h B s r.toFinset) :
    Layout d h B s r.toFinset (ordered (order d s) r).result := by
  rw [ordered_result d p.proper.1]
  split
  next a =>
    constructor <;> simp only [order_set,light,min_eq_left a] <;> assumption
  next a =>
    have h := le_of_not_ge a
    constructor <;> simp only [order_set,light,min_eq_right h]
    · exact cut_other z w p
    · ext i
      by_cases q : i ∈ r.toFinset
      · simp [q,p.proper.1 q]
      simp [q]
    exact h

namespace Layout
variable {m : List V × List V}

theorem lengths (p : Layout d h B s t m) :
    m.1.length = m.1.toFinset.card ∧ m.2.length = m.2.toFinset.card := by
  have v := length_order d m.1.toFinset
  have w := length_order d m.2.toFinset
  rw [p.first] at v;rw [p.second] at w
  exact ⟨v,w⟩

theorem cross (p : Layout d h B s t m) : ∃ f g, Cross B m.1.toFinset m.2.toFinset f g := by
  rw [p.rest];exact p.side.split

theorem decomp (p : Layout d h B s t m) : m.1.toFinset ∪ m.2.toFinset = s := by
  rw [p.rest,union_sdiff_of_subset p.side.proper.1]

theorem add (p : Layout d h B s t m) : m.1.toFinset.card+m.2.toFinset.card = s.card := by
  obtain ⟨_,_,v⟩ := p.cross
  rw [← card_union_of_disjoint v.disjoint,p.decomp]

theorem second_nonempty (p : Layout d h B s t m) : m.2.toFinset.Nonempty :=
  card_pos.mp ((card_pos.mpr p.side.nonempty).trans_le p.size)

theorem ready [DecidableEq K] (p : Layout d h B s t m) (g : Index B xs k s T) :
    Index B xs k m.2.toFinset (T.trim B xs m.1).result ∧
    reserve xs k (T.trim B xs m.1).result = reserve xs k T ∧
    (T.trim B xs m.1).time ≤ 4+100*(xs.length+1)*(k+2)*m.1.length := by
  rw [p.rest]
  exact g.trim (fun _ q => p.side.proper.1 (List.mem_toFinset.mpr q))

end Layout

end FastLDMI.Arms.DNS
