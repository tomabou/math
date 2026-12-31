import Rank2.Prime.WeightGate

/-! Soundness and completeness of the five tests for eliminating a high-degree pivot neighborhood. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
namespace Weight
open scoped Classical
variable {v a b : Fin m} {r : Rule} {p : Fin m → Fin m}

structure Control (r : Rule) (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) : Prop where
  hw : Standard W
  hs : Straight W
  hr : r.Assumes W
  hp : Represents W v p
  hd : Direct r W v p

namespace Control
variable (h : Control r W v p)
include h

theorem group (hn : r ≠ .half) : Adjusted r W v :=
  adjusted h.hw h.hs h.hr h.hd.1 hn

theorem panel (he : r = .half) : Panel W v p := by
  subst r
  exact ⟨h.hw,h.hs,h.hr,h.hp,h.hd⟩

theorem detects (q : Gate) (hq : q.active r = true)
    (hb : q.bad r W v p i j k) : q.decoded r W i j k := by
  by_contra hn
  cases q
  · obtain ⟨⟨⟨hi,ei⟩,⟨hj,ej⟩,hij⟩,h'⟩ := hb
    have ha := h.group (by intro he; subst r; contradiction)
    have he : Eligible W i k j := ⟨hij,ei,ej⟩
    exact h' ((ha.twins hi hj he).mp ((valid he).mp hn))
  · obtain ⟨⟨⟨hi,hk,ei⟩,⟨hj,hij⟩,ej⟩,h'⟩ := hb
    have ha := h.group (by intro he; subst r; contradiction)
    have he : Eligible W j k i := ⟨hij,ei,ej⟩
    exact h' ((ha.near hi hj hk he).mp ((valid he).mp hn))
  · obtain ⟨⟨⟨hi,hj,hij⟩,⟨hk,ej⟩,ei⟩,h'⟩ := hb
    have ha := h.group (by intro he; subst r; contradiction)
    have he : Eligible W i j k := ⟨hij,ei,ej⟩
    exact h' ((ha.far hi hj hk he).mp ((valid he).mp hn))
  · obtain ⟨⟨⟨hi,hj,hij⟩,ej,ei⟩,h'⟩ := hb
    have hr : r = .half := by cases r <;> first | rfl | contradiction
    subst r
    have he : Eligible W i j k := ⟨hij,ei,ej⟩
    exact h' (((h.panel rfl).outer hi hj he).mp ((valid he).mp hn)).1
  obtain ⟨⟨⟨hi,hj,hij⟩,ej,ei⟩,h'⟩ := hb
  have hr : r = .half := by cases r <;> first | rfl | contradiction
  subst r
  have he : Eligible W i j k := ⟨hij,ei,ej⟩
  exact h' (((h.panel rfl).outer hi hj he).mp ((valid he).mp hn)).2

theorem covers (hc : Checked r W v p) : Covers r W v := by
  intro i j k hi hb
  have hij := hb.1
  have ei := hb.2.1
  have ej := hb.2.2.1
  have he : Eligible W i j k := ⟨hij,ei,ej⟩
  refine (valid he).mpr ?_ hb
  by_cases hv : j = v ∨ k = v
  · exact Valid.neighbor h.hd.1 he hv
  have hj : ¬ Edge W j v → Far W j v := fun hn =>
    ⟨fun e => hv (.inl e),not_not.mp hn⟩
  by_cases hr : r = .half
  · subst r
    by_cases h' : Edge W j v
    · exact (h.panel rfl).inner hi h' he
    apply ((h.panel rfl).outer hi (hj h') he).mpr
    constructor
    · by_contra hn
      exact hc .side rfl i j k ⟨⟨⟨hi,hj h',hij⟩,ej,ei⟩,hn⟩
    by_contra hn
    exact hc .shift rfl i j k ⟨⟨⟨hi,hj h',hij⟩,ej,ei⟩,hn⟩
  have ha := h.group hr
  by_cases h' : Edge W j v
  · apply (ha.twins hi h' he).mpr
    by_contra hn
    exact hc .twins (by cases r <;> first | rfl | contradiction) i k j
      ⟨⟨⟨hi,ei⟩,⟨h',ej⟩,hij⟩,hn⟩
  by_cases hk : Edge W k v
  · apply (ha.near hi (hj h') hk he).mpr
    by_contra hn
    exact hc .near (by cases r <;> first | rfl | contradiction) k i j
      ⟨⟨⟨hi,hk,ei⟩,⟨hj h',hij⟩,ej⟩,hn⟩
  have hk' : Far W k v := ⟨fun e => hv (.inr e),not_not.mp hk⟩
  apply (ha.far hi (hj h') hk' he).mpr
  by_contra hn
  exact hc .far (by cases r <;> first | rfl | contradiction) i j k
    ⟨⟨⟨hi,hj h',hij⟩,⟨hk',ej⟩,ei⟩,hn⟩

end Control

end Weight

end Rank2.Prime
