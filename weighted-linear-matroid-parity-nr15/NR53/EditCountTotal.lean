import NR53.EditCountSupport
import NR53.SparseBillSelect

/-! An actual stop consumes its full number of changed addresses from the potential of the same witnessed trace. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
variable {L : Finset ℕ} {s t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online Held.Online.Sweep Held.Online.Flex
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}
open Alarm.Pilot (fetch message)
open Windows.Pending (span)
variable {Y : Type} {y : I → Y} {T : I → ℝ} {m n w : ℕ} {o b : Bool}
variable {N M D : I → ℕ} {P U : I → Mem ℕ} {E : I → Series} {p u : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}
  {l : Series} {H : I → Series}
open Skew Skew.Hubs Front Front.Look Bands
open Alarm hiding range
variable {π : Relay.Scan F} {c : ℕ} {γ : Device F}
open Classical
variable {W : Finset ℕ} {K : Mem ℕ}
variable {U₀ H₀ : Type} [Fintype U₀] {D₀ : Family F (Fin a.wide) U₀}
  {R₀ : Hubs D₀ H₀} {W₀ : H₀ → Wedge.FamilyOut F (Fin a.wide)}
  {z : Cabinet F}

theorem edit_step (v : Recorded J a) (r : Relay.Performs π c) (h : j < a.stops)
    (q : Look R₀ (a.states j) W₀)
    (y : Look q.peel.hubs (hopBack (a.states j)) q.peel.parts) (γ : Device F) :
    a.editSize π γ j + y.editFuel ≤ q.editFuel := by
  have l := reconstructed (g₃:=γ) v r h.le
  have x : (a.coeffIn π γ j).card = q.injected.card := by
    have t := nonzero_card (enter_correct q l (a.frame j))
    have b : #(univ.filter (fun i => closing q i ≠ 0)) = q.injected.card := by
      simp [closing,injected]
    exact t.trans b
  have u : ∀ i : Fin a.wide, heads a.wide (a.states j) i.val = topValues (a.states j) i.val :=
    fun i => tab_in _ _ i.isLt
  have d : (a.coeffOut π γ j).card = q.ejected.card :=
    nonzero_card (leave_correct q l (a.frame j) u)
  rw [editSize,x,d,labelsIn,labelsOut,stateLabels,stateLabels,state_next]
  exact q.pay_edits y l (ordered_at_stop v.toSound h.le) (a.frame j)

/-! The total volume of physical edits is linear in row count times width, initial opening records and initial nonzero stored coefficients. This statement counts all stops, including the last. -/
theorem edit_window (v : Recorded J a) (r : Relay.Performs π c) (γ : Device F)
    (q : Look R₀ z W₀) (u : z = a.states j) (b : j+k ≤ a.stops) :
    (∑ i ∈ range k, a.editSize π γ (j+i)) ≤ q.editFuel := by
  induction k generalizing U₀ H₀ D₀ R₀ W₀ z j with
  | zero => simp
  | succ k ih =>
    subst z
    rw [sum_range_succ']
    simp only [Nat.add_zero,← Nat.add_assoc,show ∀ i, j+i+1 = j+1+i by intros;omega]
    cases k with
    | zero =>
      rw [sum_range_zero,zero_add]
      exact (edit_last ..).trans q.edit_floor
    | succ k =>
      have g : j+1 < a.stops := by omega
      have h : 0 < leftTime (a.states (j+1)) := positive_steps v.script _ g
      rw [state_next] at h
      obtain ⟨y⟩ := q.next.inspect h
      have d := ih y (state_next a j).symm (by omega)
      have t := edit_step v r (by omega) q y γ
      exact (Nat.add_le_add d le_rfl).trans ((Nat.add_comm ..).le.trans t)

def editCap (a : Track F) :=
  80*((a.top+1)*(a.wide+1))+4*Cruise.initialMass a+inkCount a.wide a.start

theorem edit_total (v : Recorded J a) (r : Relay.Performs π c) (γ : Device F) :
    (∑ j ∈ range a.stops, a.editSize π γ j) ≤ a.editCap := by
  by_cases d : a.stops = 0
  · simp [d]
  obtain ⟨U,H,b,D,R,W,⟨q⟩⟩ := Cruise.covers v.toSound (Nat.pos_of_ne_zero d)
  have h := edit_window v r γ q (j:=0) rfl (k:=a.stops) (by omega)
  simp only [Nat.zero_add] at h
  exact h.trans q.edit_ceiling

end NR53.Phys.Uncut.Timeline.Track
