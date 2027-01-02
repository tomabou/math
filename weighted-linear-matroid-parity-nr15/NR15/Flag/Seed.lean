import NR15.Flag.Price
import NR53.WideLabCarry

/-! A projected frozen directory is rebuilt from the previous physical
archive. No proof-only matrix or index is part of this operation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Finset Phys Phys.Uncut Front Refill
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

theorem control_seed (h : 0 < δ) (a : I → Sheet F) (g : ∀ i, Supported (a i)) :
    Paid F (fun i => limited (a i)) (fun i => Wide.seed (a i))
      (fun i => afterTime δ (a i)) := by
  have k := fun i => (g i).ready
  have p := control_handed h a k (fun i => (g i).runs) (fun i => (g i).valid)
  have b : Paid F (fun i => limited (a i)) (fun i => directory (a i))
      (fun i => afterTime δ (a i)) :=
    p.seq ((Fast.paid_ready (fun i => component (a i))).mono
      (fun i => tape_room_after h (k i).1))
  exact b.seq ((Fast.Frozen.pay_projected _).mono (fun i =>
    (Fast.time_le (component (a i))).trans
      ((Contacts.Remap.Runs.Short.tape_room _ _).2.1.trans (tape_room_after h (k i).1))))
end NR53.Branched.Restart

namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Phys NR53.Phys.Uncut
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {h n b k : ℕ} {d : 0 < δ}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {H N K B : I → ℕ}

def seed (t : Digit.Stage F) (s : Digit.Frame F) := Restart.Wide.seed (page t s s.1.1)

theorem Waiting.seeded (q : Waiting d t s n) (z : Shape t h n b) :
    Window.Wide.WithSeed (jobAt t s) (seed t s) (high t s) (200*n) := by
  have a := q.current.stay.supported
  have p := high_lo t s
  have y := z.rank
  have r := z.span
  have i : Digit.width s ≤ 2*(t.pairs+t.rows) := q.current.stored.span
  have g := q.current.stay
  have w := (g.fresh z.rank z.span).span
  have e := (Restart.resumed_count (page t s s.1.1)).trans
    ((g.initial.full.tenfold g.initial.ordered).trans (Nat.mul_le_mul_left _
      (show Digit.width s ≤ 200*n by omega)))
  have m : Digit.height s ≤ 2*high t s := by
    have l : Digit.height s ≤ 2*t.rows := g.initial.rows
    omega
  exact ⟨Restart.Wide.seed_primitive a _,Rounds.Sweep.Wide.area_cap
    (width:=(Restart.directory (page t s s.1.1)).1.1.1.width) w a.ready.1.clipped.2 m e
      ((Nat.succ_pos _).trans_le p)⟩

local notation "A" => (fun i => rate δ (H i) (N i) (K i))
local notation "D" => (fun i => logFactor (200*N i))
local notation "R" => (fun i => Digit.Stage.record (T i) (X i))
local notation "P" => (fun i => source (T i) (X i) (H i))

variable (q : ∀ i, Waiting d (T i) (X i) (N i))
  (z : ∀ i, Shape (T i) (H i) (N i) (B i)) (l : ∀ i, B i ≤ K i)
include q z l

theorem paid_seed : Paid F R (fun i => seed (T i) (X i)) A := by
  have g := fun i => (q i).current.stay
  have x := Paid.input (F:=F) (a:=R) (T:=A)
  have y := (read_page d g).seq
    ((Restart.control_seed d _ (fun i => (g i).supported)).mono
      (fun i => ((g i).billing d).time))
  exact (x.pair x.snd.fst.fst).seq (y.mono (fun i =>
    ((g i).rate (z i).rank (z i).span (q i).current.small
      ((z i).wide.trans (Nat.mul_le_mul (l i) (l i))) d).trans (bill_le d)))

theorem paid_session :
    Paced F R (fun i => Window.Wide.feed (jobAt (T i) (X i)) (gridAt (T i) (X i))
      (high (T i) (X i)) (long (T i) (X i)) 1 (seed (T i) (X i))) A D := by
  let j i := jobAt (T i) (X i)
  let v i := gridAt (T i) (X i)
  have b := rate_budget d z l
  have p := paid_start q z l
  have c := p.fst.thenPaid ((paid_job T (fun i => freshen (T i) (X i))).mono (fun i =>
    ((q i).prepared.work (z i).rank (z i).span).trans
      ((z i).room d ((z i).solid.trans_le (l i)))))
  have x := c.pair (p.snd.pair (p.thenFixed (Fixed.num 1) b))
  exact (x.thenPaid (Window.fixed_sizes j v (fun _ => 1) b)).pair ((paid_seed q z l).paced _)

end NR15.Flag.Station

