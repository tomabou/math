import NR15.Jet.Memory
import NR15.Shell.Paid
import NR15.Press.Rank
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

open NR53.Postorder.Split NR53.Branched.Refill NR53.Nested
open NR53.Postorder.Split.Pages NR53.Phys.Reader.Collect.Balance
open NR53.Contacts.Remap NR53.Contacts.Remap.Runs.Short
abbrev printed (a : Return δ k x) := Feed.receive (page x) a.board
abbrev profile (a : Return δ k x) := Feed.profile (page x) a.board
abbrev serial (a : Return δ k x) := Restart.serial (printed a)
abbrev film (a : Return δ k x) := Restart.reduced a.new.1
abbrev source (a : Return δ k x) :=
  (Renew.input (t₁ x) (ground x) (reply x),a.board)

theorem space (x : Attempt F c) :
    wide₁ x + (t₁ x).pairs + (t₁ x).rows + 1 ≤ fund x := by
  have h := (Bay.room x).wide
  have v := (width_floor (t₁ x)).trans (buffer_N _)
  unfold fund at *
  omega

theorem line (a : Return δ k x) :
    linear (printed a).1 ≤ (fund x : ℝ) := by
  change (wide₁ x:ℝ) + ↑(t₁ x).pairs + ↑(t₁ x).rows + 1 ≤ (fund x:ℝ)
  exact_mod_cast space x

variable (A : ∀ i, Return δ k (X i))

theorem pay_received :
    Paid F (fun i => source (A i)) (fun i => printed (A i)) (fun i => (fund (X i):ℝ)) := by
  have b : Budget (fun i => (fund (X i):ℝ)) := fun i => Nat.one_le_cast.mpr
    (show 1 ≤ fund (X i) by have := space (X i);omega)
  have p := Paid.input (a:=fun i => source (A i)) (F:=F) (T:=fun i => (fund (X i):ℝ))
  have e := p.fst.thenFixed (Renew.fixed_channel F) b
  exact (e.pair (p.snd.fst.pair p.snd.snd.fst)).thenFixed fixed_dispatch b

theorem pay_profile :
    Paid F (fun i => source (A i)) (fun i => profile (A i)) (fun i => (fund (X i):ℝ)) :=
  ((pay_received A).seq ((pay_copy _).mono (fun i => line (A i)))).pair Paid.input.snd.snd.snd

theorem pay_film :
    Paced F (fun i => profile (A i)) (fun i => film (A i))
      (fun i => Shell.price (profile (A i))) (fun i => Shell.wait (profile (A i))) :=
  Shell.pay_root (z:=fun i => profile (A i)) (fun i => (A i).posted.sound)


end NR15.Jet
