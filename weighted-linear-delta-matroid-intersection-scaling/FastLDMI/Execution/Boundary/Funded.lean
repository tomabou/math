import FastLDMI.Execution.Boundary.Certificate
import FastLDMI.Execution.Boundary.Lower

/-! # Paying for every elementary instruction and nonlocal method -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000

variable {A B K : Type} {m i : ℕ} [Field K] [DecidableEq K]
variable {p : Bank m i K}

/-- Guaranteed overhead beyond the single tick accounted for by
the presence of a line. -/
def extra : Op m i K → ℕ
  | .instruction (.method k) => minimum k - 1
  | _ => 0

theorem Ready.charge (h : Ready p) {e : Op m i K}
    (c : ∀ j, call e = some j → 0 < j.ticks) :
    1 + extra e ≤ cost p e := by
  cases e with
  | basic => exact le_rfl
  | service j => exact c j rfl
  | instruction u =>
    cases u with
    | unit => exact le_rfl
    | method k =>
      have a := h.lower k
      have b := positive_minimum k
      simp only [extra,cost,ticks]
      omega

variable {l : List Piece} {t : Stream m i K}

theorem Ready.all_charges (h : Ready p) (b : ∀ j ∈ t.filterMap call, 0 < j.ticks) :
    ∀ e ∈ t, 1 + extra e ≤ cost p e := by
  intro e he
  exact h.charge (fun j u => b j (List.mem_filterMap.mpr ⟨e,he,u⟩))

theorem length_bound (h : ∀ e ∈ t, 1 + extra e ≤ cost p e) :
    t.length + (t.map extra).sum ≤ total p t := by
  induction t with
  | nil => exact le_rfl
  | cons e t ih =>
    have x := h e List.mem_cons_self
    have y := ih (fun z q => h z (List.mem_cons_of_mem _ q))
    change (e::t).length + ((e::t).map extra).sum ≤ cost p e + total p t
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

structure Funded (p : Bank m i K) (l : List Piece) : Prop extends Certified p l where
  methods : Ready p
  each : ∀ t, Replay p l t → ∀ e ∈ t, 1 + extra e ≤ cost p e
  length : ∀ t, Replay p l t → t.length + (t.map extra).sum ≤ duration l

theorem fund (r : Ready p) (s : Certified p l) (b : ∀ j ∈ jobs l, 0 < j.ticks) :
    Funded p l := by
  have aux : ∀ t, Replay p l t → ∀ e ∈ t, 1 + extra e ≤ cost p e := by
    intro t h
    exact r.all_charges (by rw [h.projections.1]; exact b)
  refine ⟨s,r,aux,?_⟩
  intro t h
  rw [← h.exact]
  exact length_bound (aux t h)

end
end FastLDMI.Boundary
