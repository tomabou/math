import Rank2.Forest.Review

/-! Newly required numerical obstructions are paid for by the
number of novel trees, including spontaneous line failures. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Charge
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K]
    {Y : Memory m p} {J : Journal Y} {P : Draft J}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K}
    {F : P.Review} {f : P.Nodes → Option (Fin p)}

theorem intact {i : Y.nodes} (hi : Y.forest.set i = P.shape (P.home i))
    (ha : P.available (P.home i)) : Y.forest.selected i = true :=
  (P.marked.keep P.legal (fun _ => true) _ hi
    (by simp [Plan.select,show P.plan.available (P.home i) from ha])).1

theorem Reviewed.failures_count (hf : P.Reviewed C R v F) (ha : answers F R f)
    (a : Fin m → Fin 2) :
    (failures F).card ≤ 4*drop Y (contract (judged F f) a) := by
  let Z := contract (judged F f) a
  let g : Y.nodes → Z.nodes := P.home
  have hs : failures F ⊆ novel g ∅ := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    have hu : P.available j := by
      by_contra hh
      rw [(hf j).2 hh] at he
      contradiction
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨i,rfl,hi⟩
    have hm := unmarked hi
    have hk := hm.2.2 (intact (P := P) hm.2.1 hu)
    change P.plan.select (ok (judged F f)) (P.home i) = true at hk
    change (F (P.home i)).failed = true at he
    rw [Plan.select,ok,judged,(ha _).closed,he] at hk
    contradiction
  have hn := (account (judged F f) a).novel_bound ∅
  rw [Finset.card_empty,Nat.zero_add] at hn
  exact (Finset.card_le_card hs).trans hn

end Rank2.Forest.Draft
