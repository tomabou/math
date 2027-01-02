import NR53.NeedleSides
import NR53.SparseBillSelect

/-! Any subset of visited positions is charged once per inspected cell, plus the aggregate cost of actual updates. This applies without a small-cardinality assumption on the inspected subset. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Front Alarm Held.Online
namespace Cruise
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : Track F}
variable {p : Alarm.Relay.Scan F} {c j : ℕ} {S : I → Track F} {k : I → ℕ}

open Front.Pulse.Journal
variable {b : Stream.Stamp} {B : I → Stream.Stamp}
open Held.Online.Sweep Held.Online.Flex Held.Online.Flex.Mass
open Alarm.Pilot (fetch message)
variable {Q : Sweep.Tape F} {s t l r i w m n : ℕ} {δ : ℝ} {J : Issuer F}
  {P : I → ℕ} {T : I → ℝ}
variable {L : Finset ℕ} (v : Selected J a) (h : 0 ≤ δ) (u : a.high ≤ t) (e₀ : a.Sparse t)
include v h u e₀

theorem bill_checked (L : Finset ℕ) :
    (∑ i ∈ L, a.checked δ i) + Held.Online.terminal δ (fetch F) a.history 1 ≤
      (L.card:ℝ)+meterFee δ a.high a.cols a.window t := by
  have p : ∑ i ∈ L, a.checked δ i ≤
      ∑ i ∈ L, ((1:ℝ)+(if i ∈ a.required then a.cell δ i else 0)) := by
    exact sum_le_sum fun i _ => by
      unfold checked
      split
      · exact le_add_of_nonneg_left zero_le_one
      rw [add_zero]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter] at p
  have q : L.filter (· ∈ a.required) ⊆ a.required := fun i b => (mem_filter.mp b).2
  have m := sum_le_sum_of_subset_of_nonneg (f:=a.cell δ) q
    (fun _ _ _ => zero_le_one.trans one_price)
  exact (add_le_add p le_rfl).trans (by
    rw [add_assoc]
    exact add_le_add le_rfl ((add_le_add m le_rfl).trans (required_meter v h u e₀)))

variable (r₁ : L ⊆ Finset.range a.stops)
include r₁

theorem bill_half (f : ℕ → ℕ) (z : ∀ i < a.stops, f i+w ≤ a.pos a.stops)
    (r : ∀ i j, i < j → f i+w ≤ f j) :
    (∑ i ∈ L, partSum (a.checked δ) (f i) w) + Held.Online.terminal δ (fetch F) a.history 1 ≤
      ((L.card*w:ℕ):ℝ)+meterFee δ a.high a.cols a.window t := by
  obtain ⟨R,_,c,p⟩ := segments (L:=L) f (a.checked δ)
    (fun i e => z i (mem_range.mp (r₁ e))) r
  rw [p,← c]
  exact bill_checked v h u e₀ R

theorem firsts :
    (∑ i ∈ L, a.firstChecked δ i) + Held.Online.terminal δ (fetch F) a.history 1 ≤
      ((L.card*a.length:ℕ):ℝ)+meterFee δ a.high a.cols a.window t :=
  bill_half v h u e₀ r₁ a.pos (fun _ => in_front) (fun i j e => (spread i j e).1)

theorem seconds :
    (∑ i ∈ L, a.secondChecked δ i) + Held.Online.terminal δ (fetch F) a.history 1 ≤
      ((L.card*a.length:ℕ):ℝ)+meterFee δ a.high a.cols a.window t :=
  bill_half v h u e₀ r₁ a.middle (fun _ => in_back) (fun i j e => (spread i j e).2)

end Cruise
end NR53.Phys.Uncut.Timeline.Track
