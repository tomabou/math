import NR53.RelayJournal
import NR53.RelayCredit

/-! The cumulative execution charge is bounded by the three counts, uniformly over every admissible stream. The reference motion need not know the contents of the physical queues. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}

theorem Valid.bound (h : Valid b₀ ops board ref w n) (b : Performs p c) :
    (∑ j ∈ Finset.range n, fee p (job p b₀ ops board j) w) ≤
      (invoice c w (boot b₀).1 ops n:ℝ) := by
  obtain ⟨d,_,_,e⟩ := h.account b le_rfl
  rw [invoice_eq] at e
  have k := (Nat.le_add_right _ _).trans e
  unfold fee job
  dsimp only
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr k

theorem Valid.effect (h : Valid b₀ ops board ref w n) (b : Performs p c) (l : i < n) :
    ∃ d d', view d = model b₀ ops ref i ∧
      Effect (record p b₀ ops board i).1 d (ops i) (ref i) (record p b₀ ops board (i+1)) d' := by
  obtain ⟨d,r,t,_⟩ := h.account b l.le
  obtain ⟨d',_,g,_⟩ := correct b r ((h i l).real record_plan t)
  rw [record_step]
  exact ⟨_,_,t,g⟩

theorem Valid.reply (h : Valid b₀ ops board ref w n) (b : Performs p c) (l : i < n)
    (e : tag (ops i) = 2) :
    let y := (record p b₀ ops board (i+1)).2
    y.1 = delta (ref i) ∧ distinct y.2.2 ∧
      ∀ j r, (∃ s, listed y.2.2 (directed s j r)) ↔
        Touch (boot b₀).1 (frontPrice (ref i)) (frontSpeed (ref i)) (delta (ref i)) j r := by
  obtain ⟨_,_,_,g⟩ := h.effect b l
  obtain ⟨v,k,r,_⟩ := g.jump e
  rw [record_plan] at r
  exact ⟨v,k,r⟩

end NR53.Alarm.Relay
