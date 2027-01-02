import NR53.SparseValuesPhases
import NR53.ChangeLookFuel

/-! Define the four exact supports separately from the programs that must enumerate them. Coefficients are measured by scalar zero tests. -/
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

def nonzeroAt (n : ℕ) (f : Held.Offset F) :=
  (range n).filter fun i => (f i).2 ≠ 0

theorem nonzero_le : (nonzeroAt n f).card ≤ n := (card_filter_le ..).trans (card_range _).le

theorem nonzero_card {α : Fin n → Fin n} {ξ : Fin n → F} (h : Directions m α ξ f) :
    (nonzeroAt (n+1) f).card = #(univ.filter fun i => ξ i ≠ 0) := by
  rw [nonzeroAt,card_filter,sum_range_succ',card_filter,← Fin.sum_univ_eq_sum_range,h.start]
  simp only [ne_eq,not_true_eq_false,ite_false,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [h.entry i,pointer]

def labelsIn (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  alteredAt (a.wide+1) (a.stateLabels i) (a.stageLabels π γ i)

def labelsOut (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  alteredAt (a.wide+1) (a.stateLabels (i+1)) (a.stageLabels π γ i)

def coeffIn (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  nonzeroAt (a.wide+1) (entering (a.dockAt π γ i))

def coeffOut (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  nonzeroAt (a.wide+1) (leaving (a.resumeAt π γ i))

def editSize (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  (a.labelsIn π γ i).card + (a.labelsOut π γ i).card +
  (a.coeffIn π γ i).card + (a.coeffOut π γ i).card

theorem edit_last (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :
    a.editSize π γ i ≤ 4*(a.wide+1) := by
  have h : (a.labelsIn π γ i).card ≤ a.wide+1 := altered_le
  have z : (a.labelsOut π γ i).card ≤ a.wide+1 := altered_le
  have q : (a.coeffIn π γ i).card ≤ a.wide+1 := nonzero_le
  have l : (a.coeffOut π γ i).card ≤ a.wide+1 := nonzero_le
  unfold editSize
  omega

end NR53.Phys.Uncut.Timeline.Track
