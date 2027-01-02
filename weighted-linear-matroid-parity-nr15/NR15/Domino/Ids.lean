import NR15.Domino.Input
import NR15.Domino.Data
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}


theorem old_room (r : ∀ i, Fits (A i) (T i) (E i)) :
    Restart.Room (fun i => Contact.header (limited (Bay.entry (X i)))) T :=
  ⟨budget r,fun i => (Nat.cast_le.mpr (width_in (X i))).trans (r i).space,
    fun i => (Nat.cast_le.mpr (show (t₁ (X i)).pairs ≤ fund (X i) by
      have := space (X i);omega)).trans (r i).space,
    fun i => (Nat.cast_le.mpr (show (t₁ (X i)).rows ≤ fund (X i) by
      have := space (X i);omega)).trans (r i).space⟩

abbrev index (x : Attempt F c) := Contact.pos (sent (Bay.entry x))

theorem read_index (r : ∀ i, Fits (A i) (T i) (E i)) (w : 0 < δ) :
    Paid F (instanceIn X) (fun i => index (X i)) T := by
  have u := old_room r
  have v := (incoming_sheet r w).seq (Contact.paid_handles _ u u.n
    (fun i => (Nat.cast_le.mpr (le_of_eq (input_size (X i)))).trans (u.n i)))
  exact v.snd.congr fun i => congrArg Prod.snd (Contact.limited_handles _)


end NR15.Jet
