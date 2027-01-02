import NR15.Flag.GateChain

/-! The projection of the retirement criterion needed for
counting overlaps. It also accepts a direct proof at level one
when the marked side contribution is empty. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open Finset

structure Advance (L k : ℕ) (hit earlier after : Prop) : Prop where
  keep : earlier → after
  cheap : hit → k < L → after
  large : hit → k < L → ¬ earlier

theorem Limited.advance {L k : ℕ} {hit earlier after : Prop}
    (h : Limited L k hit earlier after) : Advance L k hit earlier after := by
  obtain ⟨d,v,h⟩ := h
  exact ⟨h.keep,fun w m => h.cheap w (v.trans_lt m),
    fun w m => h.large w (v.trans_lt m)⟩

namespace Advance
variable {L n : ℕ} {used : ℕ → ℕ} {hit earlier : ℕ → Prop}
  {X : ℕ → Type} {prior : ∀ j, X j → Prop}

theorem passage
    (t : ∀ i < n, Advance L (used i) (hit i) (earlier i) (earlier (i+1))) :
    Passage (range n) used hit earlier L := by
  refine ⟨?_,fun i hi => (t i (mem_range.mp hi)).cheap,
    fun i hi => (t i (mem_range.mp hi)).large⟩
  intro i hi j hj h a
  have m := mem_range.mp hj
  clear hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · rwa [← eq]
    exact (t _ (by omega)).keep (ih lt (by omega))

theorem descending
    (next : ∀ i < n, ∀ x : X (i+1),
       ∃ y : X i, Advance L (used i) (hit i) (prior i y) (prior (i+1) x))
    (start : X n) :
    ∃ older : ℕ → Prop, older n = prior n start ∧
      ∀ i < n, Advance L (used i) (hit i) (older i) (older (i+1)) := by
  induction n with
  | zero => exact ⟨fun _ => prior _ start,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨y,h⟩ := next n (Nat.lt_succ_self n) start
    obtain ⟨p,e,k⟩ := ih (fun i l => next _ (Nat.lt_succ_of_lt l)) y
    refine ⟨fun i => if i = n+1 then prior (n+1) start else p i,by simp,?_⟩
    intro i u
    by_cases q : i = n
    · subst i
      simpa [e] using h
    simp only [ite_eq_right (show i ≠ n + 1 from u.ne),
      ite_eq_right (show i + 1 ≠ n + 1 from by omega)]
    exact k _ (by omega)

theorem overlap [DecidablePred hit]
    (next : ∀ i < n, ∀ x : X (i+1),
       ∃ y : X i, Advance L (used i) (hit i) (prior i y) (prior (i+1) x))
    (start : X n) :
    L * #((range n).filter hit) ≤ L + ∑ i ∈ range n, used i := by
  obtain ⟨_,_,w⟩ := descending next start
  exact (passage w).count

end Advance
end NR15.Flag.Pf.Tag.Setting

