import Rank2.Forest.Visit
import Rank2.Forest.CapFlags

/-! A paid stopping test. The three masks are scanned separately.
The outside and inside requests are disjoint by construction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Visit.Demand
open Internal

variable {m p k d : ℕ} {Y : Memory m p} {A : Wire} {K : Type}
    [Field K] {o : Visit Y} {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {single : Bool}

abbrev Port (Y : Memory m p) := Fin m ⊕ Y.nodes ⊕ Y.nodes

def flag (o : Visit Y) : Port Y → Bool
  | .inl i => decide (i ∈ o.first.starts)
  | .inr (.inl i) => decide (i ∈ o.first.outside)
  | .inr (.inr i) => decide (i ∈ o.reply.chosen)

def needed (single : Bool) (d : ℕ) := if single then 1 else (d+7)/8

def check (o : Visit Y) (single : Bool) (d : ℕ) : Select A Bool :=
  (CapList.run (flag o) (needed single d)).bind fun a => .label a.2

theorem count_eq (ho : o.Valid single k C R v u) :
    (CapList.flagged (flag o)).card = o.demand := by
  have hs {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) :
      (∑ i : I, if i ∈ s then 1 else 0) = s.card := by
    rw [← Finset.sum_filter]
    simp
  rw [ho.total,CapList.flagged,Finset.card_filter]
  simp only [Port,Fintype.sum_sum_type,flag,decide_eq_true_eq,hs]

theorem checked [DecidableEq K] (g : Gauge K) (x : A K)
    (ho : o.Valid single k C R v u) (d : ℕ) :
    Selects g (check o single d) x (fun t => t = true ↔ o.Advance single d)
      (24*width m) 0 := by
  have hs : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  refine ((CapList.run_ok g x (flag o) (needed single d)).map ?_).weaken ?_ le_rfl
  · rintro _ rfl
    simp only [decide_eq_true_eq,count_eq ho]
    unfold Advance needed
    split <;> omega
  unfold Port width
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  omega

end Visit.Demand
end Rank2.Forest
