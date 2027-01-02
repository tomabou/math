import NR15.Bluff.Build
import NR15.Domino.Response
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

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 550000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill



abbrev Cache (F : Type) := Branched.Sheet F × Boat.Bundle F
abbrev cache (a : Return δ k x) : Cache F :=
  (limited (Bay.entry x),a.cargo)
abbrev output (a : Return δ k x) (key : Mem ℕ) :=
  ((a.output (a.returnGrid key)).code,a.log key,cache a)

variable (r : ∀ i, Fits (A i) (T i) (E i)) (p : 0 < δ)
include r p

theorem pay_mix :
    Paced F (instanceIn X) (fun i => (A i).mix) T E := by
  have b := Raise.sprint_run (a:=fun i => (A i).q.group) (hot_solves F)
    (fun i => (A i).q.trip.floor.smooth)
  exact ((begin_batch r p).snd.seq ((b.mono (fun i => (r i).marks)).cap
    (fun i => (r i).delay))).snd.snd

theorem pay_cache :
    Paced F (instanceIn X) (fun i => cache (A i)) T E := by
  have w := (begin_batch r p).snd.fst.fst
  have g := (slips r p).thenPaid ((Snow.pay_tags (fun i => (A i).skin)
    (x:=fun i => (A i).q.out.1) (fun i => (A i).read)).mono (fun i => (r i).last))
  have u := (deliver r p).thenPaid ((pay_profile A).mono (fun i => (r i).space))
  exact ((incoming_sheet r p).paced E).pair (w.pair ((pay_mix r p).pair (g.pair u.fst.snd.snd)))

omit r in
theorem pay_result (pf : ∀ i, Bay.Proof (A i) (B i) (U i))
    (f : ∀ i, Full (A i) (B i) (U i) (T i) (E i)) (l : ∀ i, Bay.charge (X i) ≤ T i) :
    Paced F (instanceIn X) (fun i => output (A i) (B i)) T E := by
  have v := fun i => (f i).toFits
  have y := write v p
  have u := Paced.input (a:=instanceIn X) (F:=F) (T:=T) (Q:=E)
  have g := u.fst.snd.fst
  have s : Fixed F (fun i : ℕ => i+1) := by circuit
  have w := u.fst.fst.thenFixed s (budget v)
  have h := w.pair ((g.fst.pair ((g.snd.fst.fst.pair y.fst).pair (returned pf f p))).pair y.snd)
  exact h.pair ((Bay.pay_log v p (held pf f p) l).pair (pay_cache v p))


end NR15.Jet
