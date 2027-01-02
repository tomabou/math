import NR15.Cascade.Picking
import NR15.Cascade.Passage
import NR15.Cascade.Service
import NR15.Wake.Schedule
import NR15.Jet.Table
import NR15.Cascade.Tickets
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


structure Full (a : Return δ k x) (key : Mem ℕ) (u : ℕ) (T : ℝ) (E : ℕ)
    : Prop extends Fits a T E where
  logbook : a.T + a.q.k * (wide₁ x:ℝ) ≤ T
  first : Cascade.Charges δ (fund x) (Bay.Run.panel x) (rate₁ x) (a.toll u) T
  second : Cascade.Charges δ (fund x) (block x) (rate₁ x) (a.toll u) T
  third : Spur.price δ (fund x) (block x) (a.heavy key) ≤ T

variable (pf : ∀ i, Bay.Proof (A i) (B i) (U i))
  (r : ∀ i, Full (A i) (B i) (U i) (T i) (E i)) (w : 0 < δ)
include pf r w

theorem held : Paced F (instanceIn X) B T E :=
  record (fun i => (r i).toFits) w pf (fun i => (r i).logbook)

theorem incoming :
    Paced F (instanceIn X) (fun i => (A i).pre (B i)) T E := by
  have b := combined (fun i => (r i).toFits) w
  have s := b.fst.fst.fst.snd.snd
  have d := b.fst.fst.fst.fst.snd.snd.fst.thenFixed enlarge (budget (fun i => (r i).toFits))
  exact ((s.fst.fst.pair d).pair (b.snd.fst.snd.pair s.snd.fst.fst)).pair
    (s.snd.snd.fst.fst.fst.pair (held pf r w))

theorem outgoing :
    Paced F (instanceIn X) (fun i => (A i).post (B i)) T E := by
  have s := open_stem (fun i => (r i).toFits) w
  have j := s.snd.snd
  have b := (slips (fun i => (r i).toFits) w).thenPaid
    ((board A).mono (fun i => (r i).last))
  exact ((j.fst.fst.pair s.fst.snd.snd.fst).pair (b.snd.pair j.snd.fst.fst)).pair
    (j.snd.snd.fst.fst.fst.pair (held pf r w))


end NR15.Jet
