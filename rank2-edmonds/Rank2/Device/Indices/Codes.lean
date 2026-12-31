import Rank2.Device.Indices.Base
import Rank2.OnlineMerge.Constants
import Rank2.Prime.WeightGate

/-!
Dense ordinal labels are distinct from comparison keys. Cardinality
controls labels even when an ambient subtype has many missing keys.
The determinant template in online merge applies factorial to 3.
-/
set_option autoImplicit false
namespace Rank2.Device.Indices
open Online Online.Address

variable {I A : Type} [Numbered I] [Fintype I] {b : ℕ}

/-- Includes the sentinel used when an object is not in the set. -/
structure Labels (I : Type) [Numbered I] (b : ℕ) : Prop where
  cardinal : (Numbered.size I).size ≤ b
  positions : ∀ i : I, (Numbered.code i).val.size ≤ b
  optional : ∀ i : Option I, (Numbered.serial i).size ≤ b
  threshold : (Numbered.size (Option I)).size ≤ b+1

theorem labels (h : (Fintype.card I).size ≤ b) : Labels I b := by
  have hh : (Numbered.size I).size ≤ b := (congrArg Nat.size Numbered.size_card).le.trans h
  refine ⟨hh,fun i => (Nat.size_le_size (Numbered.code i).isLt.le).trans hh,
    fun i => (Nat.size_le_size (Numbered.serial_bound i)).trans h,?_⟩
  exact (succ_size _).trans (Nat.add_le_add_right hh _)

theorem labels_depth (s : Store I A) : Labels I s.tree.depth :=
  labels (card_size s)

theorem labels_ambient [Address I] : Labels I (span I).size :=
  labels (Nat.size_le_size (card_span I))

theorem labels_of_output {K : Type} [Field K] [DecidableEq K] {N c a : ℕ}
    {U V : Wire} {p : Code U (Table I V)} (e : EC p c a)
    (h : K → ℕ) {x : Storage U K} {y : U K} (hx : Rep N U x y) :
    Labels I (limit (N+(p.run h y).work)) :=
  labels ((card_size (e.run h x).val).trans (e.ok h hx).rep.1)

/-- Multiplication before adding the minor position. -/
theorem numbered_product {J : Type} [Numbered J] [Fintype J] (i : I) (j : J) :
    let k := (Fintype.card I).size + (Fintype.card J).size
    ((Numbered.code i).val * Numbered.size J).size ≤ k ∧
      (Numbered.code (i,j)).val.size ≤ k ∧ (Numbered.size (I × J)).size ≤ k := by
  have ht := labels (I:=I) (b:=(Fintype.card I).size) le_rfl
  have hu := labels (I:=J) (b:=(Fintype.card J).size) le_rfl
  have hv := (mul_size _ _).trans (Nat.add_le_add ht.cardinal hu.cardinal)
  exact ⟨(mul_size _ _).trans (Nat.add_le_add (ht.positions i) hu.cardinal),
    (Nat.size_le_size (Numbered.code (i,j)).isLt.le).trans hv,hv⟩

theorem gate :
    Dense Prime.Weight.Gate ∧ Labels Prime.Weight.Gate 3 := by
  have e : Dense Prime.Weight.Gate := Numbered.size_card
  refine ⟨e,labels ?_⟩
  rw [← Numbered.size_card]
  exact le_rfl

open Merge

/-- The variable `s` in the surrounding merge algorithm is absent
from both of these loops. The coefficient rank is fixed to two. -/
theorem template :
    (Formula.indices (Block 1 2 ⊕ Unit)).length = 3 ∧
    (Formula.indices (Equiv.Perm (Block 1 2 ⊕ Unit))).length = 6 ∧
    Labels (Equiv.Perm (Block 1 2 ⊕ Unit)) 3 ∧
    ∀ n ≤ Numbered.size (Block 1 2 ⊕ Unit), n.factorial.size ≤ 3 := by
  refine ⟨List.length_ofFn, List.length_ofFn, labels ?_,?_⟩
  · rw [← Numbered.size_card]
    exact le_rfl
  intro n hn
  exact (Nat.size_le_size (Nat.factorial_le hn)).trans le_rfl

end Rank2.Device.Indices
