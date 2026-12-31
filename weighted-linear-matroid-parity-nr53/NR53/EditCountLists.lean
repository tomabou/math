import NR53.EditCountSupport
import NR53.UncutFund

/-! The exact supports satisfy both physical interfaces. In particular all label stores have the same zero padding outside the physical domain. -/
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

def addresses (W : Finset ℕ) : Series := (W.card,pointAt W 0)

theorem addresses_eq (W : Finset ℕ) :
    members (addresses W) = W := point_image W 0

theorem exact_support : Supports n f (addresses (nonzeroAt n f)) := by
  constructor
  · exact fun _ v => mem_range.mp (mem_filter.mp (point_mem 0 v)).1
  intro j l d
  rw [addresses_eq]
  exact mem_filter.mpr ⟨mem_range.mpr l,d⟩

theorem exact_change (z : ∀ i, n ≤ i → p i = u i) :
    covered n p u (addresses (alteredAt n p u)) := by
  constructor
  · exact fun _ v => (mem_altered.mp (point_mem 0 v)).1
  intro i g
  rw [addresses_eq]
  exact mem_altered.mpr ⟨lt_of_not_ge (fun b => g (z i b)),g⟩

theorem no_spill (v : Recorded J a) (r : Relay.Performs π c) (h : i < a.stops)
    (γ : Device F) (j : ℕ) :
    ∀ k, a.wide+1 ≤ k → a.stateLabels j k = a.stageLabels π γ i k := by
  intro k d
  have z := (stop_dims (γ:=γ) v r h).2
  rw [stateLabels,owners,names,v.toSound.length_at j,tab_out _ _ d,stageLabels,labels]
  exact (tab_out _ _ (z.le.trans d)).symm

theorem exact_arrival (v : Recorded J a) (r : Relay.Performs π c) (h : i < a.stops) :
    Arrival a π γ i (addresses (a.labelsIn π γ i)) (addresses (a.coeffIn π γ i)) :=
  ⟨exact_change (no_spill v r h γ i),exact_support⟩

theorem exact_departure (v : Recorded J a) (r : Relay.Performs π c) (h : i < a.stops) :
    Departure a π γ i (addresses (a.labelsOut π γ i)) (addresses (a.coeffOut π γ i)) :=
  ⟨exact_change (no_spill v r h γ (i+1)),exact_support⟩

end NR53.Phys.Uncut.Timeline.Track
