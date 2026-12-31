import Rank2.Forest.Revive
import Rank2.Forest.Frozen
import Rank2.Forest.Supplement

/-! Selecting an initial list of partners at an interval boundary.
Once all recorded partners of A have been absorbed, either the owner of
A has doubled or every old exterior entry is proportional to one row. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Atlas
open Internal Charge Space

variable {m : ℕ} {I H J K : Type} [Field K] [Fintype H]
    {F : Atlas m H} {C : Mid m K} {b : Right m K}
    {R : Matrix (Line m) J K} {B : Support m} {i j : H}
    {p : Line m} {s : Finset H}

def crosses (F : Atlas m H) (C : Mid m K) (b : Right m K) (p : Line m) (i j : H) :=
  i ≠ j ∧ ∃ u v : Line m, F.set i u.1 = true ∧ F.set j v.1 = true ∧
    Space.residual b p (C * F.Q C b) u v ≠ 0

structure Partners (F : Atlas m H) (C : Mid m K) (b : Right m K) (p : Line m)
    (i : H) (s : Finset H) : Prop where
  size : s.card ≤ count (F.set i)
  good : ∀ j ∈ s, F.crosses C b p i j
  full : s.card = count (F.set i) ∨ ∀ j, F.crosses C b p i j → j ∈ s

theorem list_exists (F : Atlas m H) (C : Mid m K) (b : Right m K) (p : Line m) (i : H) :
    ∃ s, F.Partners C b p i s := by
  classical
  let S := Finset.univ.filter (F.crosses C b p i)
  by_cases he : count (F.set i) ≤ S.card
  · obtain ⟨s,hs,hh⟩ := Finset.exists_subset_card_eq he
    exact ⟨s,hh.le,fun _ h => (Finset.mem_filter.mp (hs h)).2,Or.inl hh⟩
  · exact ⟨S,(not_le.mp he).le,fun _ h => (Finset.mem_filter.mp h).2,
      Or.inr (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

theorem lists_bound (h : F.Valid C b R) {p : H → Line m} {s : H → Finset H}
    (hs : ∀ i, F.Partners C b (p i) i (s i)) :
    (∑ i, (s i).card) ≤ m :=
  (Finset.sum_le_sum (fun i _ => (hs i).size)).trans (total_count_le _ h.apart)

theorem Partners.record (h : F.Partners C b p i s) (hv : F.Valid C b R) (hj : j ∈ s) :
    ∃ q : Line m, F.set i q.1 = true ∧
      ∃ u v, Record F.active (F.set j) (detector b p q * C) C b R u v := by
  obtain ⟨_,q,r,hq,hr,he⟩ := h.good j hj
  exact ⟨q,hq,hv.initial_record hr he⟩

omit [Fintype H] in
theorem tree_pos (F : Atlas m H) (j : H) : 1 ≤ count (F.set j) := by
  apply Finset.card_pos.mpr
  exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(F.tree j).mem⟩⟩
theorem Partners.growth (h : F.Partners C b p i s) (hv : F.Valid C b R)
    (hi : Inside (F.set i) B) (hs : ∀ j ∈ s, Inside (F.set j) B) :
    count (F.set i) + s.card ≤ count B := by
  classical
  have hm := extra_count (fun j : s => F.set j)
    (fun k l hk => hv.apart k l (fun he => hk (Subtype.ext he)))
    (fun j => hs j j.property) hi (fun j => hv.apart i j (h.good j j.property).1)
  refine (Nat.add_le_add_left ?_ _).trans hm
  calc
    _ = ∑ _j : s, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => tree_pos F j

theorem Partners.unsaturated (h : F.Partners C b p i s) (hv : F.Valid C b R)
    (hi : Inside (F.set i) B) (hs : ∀ j ∈ s, Inside (F.set j) B)
    (hsmall : count B < 2 * count (F.set i))
    {q r : Line m} (hq : F.set i q.1 = true) (hr : B r.1 = false) :
    Space.residual b p (C * F.Q C b) q r = 0 := by
  cases ha : F.active r.1
  · rw [residual_apply,hv.zero_entry ha,hv.zero_entry ha,mul_zero,mul_zero,sub_zero]
  obtain ⟨j,hj⟩ := hv.cover _ ha
  have hne : i ≠ j := fun e => by subst j; rw [hi _ hj] at hr; contradiction
  by_contra hn
  rcases h.full with hfull|hfull
  · have := h.growth hv hi hs
    omega
  · have he := hs j (hfull j ⟨hne,q,r,hq,hj,hn⟩) _ hj
    rw [hr] at he
    contradiction

end Rank2.Forest.Atlas
