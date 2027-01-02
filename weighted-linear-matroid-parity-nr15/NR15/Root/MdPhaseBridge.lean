import NR15.Root.MdPhase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Phase
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR15.Height NR15.Tier.Track Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {m t k l : ℕ}
  {κ ω ν : Archive F (Fin n)} {π : Fin n → ℤ} {Δ : Finset (Fin n)} {cut : ℕ → Option ℤ}

variable {d : ℕ → ℕ} {paid : ℕ → Prop}

structure Bridge (κ ν : Archive F (Fin n)) (d : ℕ → ℕ) (cut : ℕ → Option ℤ)
    (paid : ℕ → Prop) : Prop where
  inj : ∀ i < κ.count, ∀ j < κ.count, d i = d j → i = j
  pos : ∀ i < κ.count, d i < ν.count
  shape : ∀ i < κ.count, ∀ a, ν.zone (d i) a ↔ κ.zone i a
  hits : ∀ i < ν.count, cut i ≠ none → ¬paid i → ∃ k < κ.count, d k = i
  starts : ∀ i < κ.count, cut (d i) ≠ none → ¬paid (d i) →
    beginAt ν (d i) = beginAt κ i ∧ lengthAt ν (d i) = lengthAt κ i
  edges : ∀ i < κ.count, cut (d i) ≠ none → ¬paid (d i) →
    ∀ j, Edge ν (d i) j → ∃ l, Edge κ i l ∧ d l = j

namespace Bridge
variable (v : Bridge κ ν d cut paid)
include v

theorem transfer (h : k < κ.count) :
    tally ν cut (d k) - (if paid (d k) then (5:ℤ) else 0) ≤ tally κ (cut ∘ d) k := by
  have s : (cut ∘ d) k = cut (d k) := rfl
  by_cases e : cut (d k) = none
  · rw [idle _ e,idle _ (s.trans e)]
    split <;> omega
  by_cases f : paid (d k)
  · rw [ite_eq_left f,tally,tally]
    have := (meet_bound (cut (d k)) (beginAt ν (d k)) (lengthAt ν (d k))).2
    have := (meet_bound ((cut ∘ d) k) (beginAt κ k) (lengthAt κ k)).1
    split_ifs <;> omega
  obtain ⟨a,b⟩ := v.starts _ h e f
  rw [ite_eq_right f,sub_zero,tally,tally,s,a,b]
  have z : linked ν cut (d k) → linked κ (cut ∘ d) k := by
    rintro (x|⟨j,y,w⟩)
    · exact (e x).elim
    obtain ⟨l,r,rfl⟩ := v.edges _ h e f _ y
    refine .inr ⟨l,r,?_⟩
    rw [s,← b];exact w
  split_ifs <;> first | omega | tauto

theorem support (u : Touches ν cut (↑Δ)) : Touches κ (cut ∘ d) (↑Δ) := by
  intro k h e
  obtain ⟨i,w,p⟩ := u _ (v.pos k h) e
  exact ⟨i,w,(v.shape _ h i).mp p⟩

theorem total :
    ∑ i ∈ range ν.count, tally ν cut i ≤
      ∑ i ∈ range κ.count, tally κ (cut ∘ d) i + 5*((range ν.count).filter paid).card := by
  let q := fun i => tally ν cut i - (if paid i then (5:ℤ) else 0)
  have le : ∑ i ∈ range ν.count, q i ≤ ∑ i ∈ range κ.count, tally κ (cut ∘ d) i := by
    have sub : (range κ.count).image d ⊆ range ν.count := by
      intro i h
      obtain ⟨k,a,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (v.pos k (mem_range.mp a))
    have inj : Set.InjOn d (range κ.count) :=
      fun i a j b => v.inj i (mem_range.mp a) j (mem_range.mp b)
    rw [← sum_sdiff sub,add_comm]
    refine le_trans (add_le_of_nonpos_right ?_) ?_
    · apply sum_nonpos
      intro i a
      obtain ⟨a,b⟩ := mem_sdiff.mp a
      by_cases e : cut i = none
      · simp only [q,idle _ e];split <;> omega
      have p : paid i := by
        by_contra f
        obtain ⟨k,h,y⟩ := v.hits _ (mem_range.mp a) e f
        exact b (mem_image.mpr ⟨k,mem_range.mpr h,y⟩)
      have := (meet_bound (cut i) (beginAt ν i) (lengthAt ν i)).2
      simp only [q,p,ite_true,tally]
      split <;> omega
    rw [sum_image inj]
    exact sum_le_sum fun i a => v.transfer (mem_range.mp a)
  simp only [q,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at le
  rw [sub_le_iff_le_add,mul_comm _ (5:ℤ)] at le
  exact le
end Bridge
end NR15.Root.Phase
