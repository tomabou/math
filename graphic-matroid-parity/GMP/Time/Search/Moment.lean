import GMP.Time.Search.Positive

/-!
# Clock and dummy witnesses at the actual stopping instant
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI Names Ordered.Input Finset UMP.Frozen

theorem pair_single {V : Type} [DecidableEq V] {B : Support V} (h : B.Covers)
    (e : V × V) (he : e ∈ B.dummy) (u : V × V) (hu : u ∈ B.dummy)
    (eq : e.2 = u.2) : e = u := by
  by_contra ne
  let q := e.2
  let score (e : V × V) : ℤ := (if q = e.1 then 1 else 0) + (if q = e.2 then 1 else 0)
  have pos (x : V × V) : 0 ≤ score x := by unfold score; split_ifs <;> omega
  have sub : ({e,u} : Finset (V × V)) ⊆ B.dummy := insert_subset he (singleton_subset_iff.mpr hu)
  have a : (∑ x ∈ ({e,u} : Finset (V × V)), score x) ≤ degree B.dummy q :=
    sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x)
  rw [sum_pair ne] at a
  have big : 1 ≤ score e := by unfold score q; split_ifs <;> first | omega | contradiction
  have also : 1 ≤ score u := by
    unfold score q
    rw [ite_eq_left eq]
    split <;> omega
  have real : 0 ≤ degree B.real q := sum_nonneg (fun x _ => pos x)
  have cover := h q
  have low : 0 ≤ UMP.Frozen.hit B.singles q := by unfold UMP.Frozen.hit; split <;> omega
  have high : UMP.Frozen.hit B.vertices q ≤ 1 := by unfold UMP.Frozen.hit; split <;> omega
  omega

variable {n m k j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {f : Family (Node n m)}

theorem Sound.moment (a : Sound f t) (hs : UMP.Independent A s)
    (hit : (Reverse.execute A s (2*m+n) k).1 = .hit t j x y) :
    Dated f (config A s) t j := by
  obtain ⟨clock,_,_,st,facts⟩ := Reverse.hit_frozen_input hs (Nat.le_add_right _ _) hit
  obtain ⟨B,_,_,_,pairs,labels,_⟩ := Reverse.hit_support hs (Nat.le_add_right _ _) hit
  refine ⟨a,clock,facts.blocks.covered,?_,st.split⟩
  rw [← pairs]
  exact pair_single labels.cover

end GMP.Search.Cuts.Family
