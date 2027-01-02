import NR15.Flag.VesselOpening
import NR15.Flag.VesselAt
import NR15.Flag.SailCash
import NR15.Flag.SailPlan
import NR15.Flag.AliasAdd
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Liner
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ}

/-- Input for one maximal chain. The shared lists and raw rank index
are already available throughout the epoch. -/
abbrev Request (F : Type) :=
  ((Sail.Agenda F × ℕ) × Lists F × ℕ × ℕ) × TagTree.Array × Mix.Shelf × Grid F × Grid F

variable (a : Request F)

def order : Sail.Job F := (a.1.1.1.1.1,a.1.1.2)
def survey : Sail.Survey F := (a.1.1.1,Sail.plan (order a))
def startAt := (survey a).2.2.2 0
def route := Sail.route (survey a).1 (startAt a).1
def inspect : Wharf.Input F := (route a,Wharf.center (route a).2)
def packet := (Wharf.read (inspect a)).2
def side := Mix.armShelf (packet a)
def request : Splice.Input F :=
  (((order a).1.1.1,(startAt a).1),(a.2.2.1,side a),route a,a.2.2.2)
def front : Header F := head (survey a) a.1.2.1 a.1.2.2.1 a.1.2.2.2
def state : State F :=
  (front a,((survey a).1.2.2.1,a.2.1,Splice.carry (request a),0,
    Wharf.beginAt (route a).2,packet a),startup F (packet a))
def enter : (Mix.Shelf × Mix.Shelf × Grid F) × State F :=
  ((Splice.join (request a),side a,Splice.effect (request a)),state a)

structure Ready (w : ℝ) : Prop where
  trial : Splice.Ready (request a) w
  count : (Sail.count (order a):ℝ) ≤ w
  size : ((Bundle.count (packet a)+1:ℕ):ℝ) ≤ w
  width : ∃ b, Sail.suited (survey a) b ∧ ((survey a).2.1:ℝ)*((b:ℝ)+1) ≤ w

theorem read_fixed :
    Fixed F (fun u : Sail.Survey F => Sail.route u.1 (u.2.2.2 0).1) :=
  ((show Fixed F (fun u : Sail.Survey F => (u.1,u.2.2.2 0)) by circuit).seq
    Sail.ticketFixed).fst

variable (x : ι → Request F)
    (v : ∀ i, Ready (x i) (T i))
include v
theorem paid_survey : Paid F x (survey ∘ x) T := by
  have b : Budget T := fun i => (v i).trial.one
  have e : Fixed F (order (F:=F)) := by circuit
  exact ((((Fixed.var.paid x b).fst.fst.fst).pair
    ((e.paid x b).seq (Sail.plan_paid b (fun i => (v i).count)))))

theorem paid_packet : Paid F x (packet ∘ x) T := by
  have b : Budget T := fun i => (v i).trial.one
  have c := (paid_survey x v).thenFixed read_fixed b
  have r : Paid F x (inspect ∘ x) T := c.pair c.snd.snd.snd.fst
  exact (r.seq (Wharf.paid_read.app b (fun i => (show
    (Bundle.count (packet (x i)) : ℝ) ≤ T i from
      (Nat.cast_le.mpr (Nat.le_succ _)).trans (v i).size)))).snd

theorem paid_request : Paid F x (request ∘ x) T := by
  have b : Budget T := fun i => (v i).trial.one
  have p := Fixed.var.paid (F:=F) x b
  have y := paid_survey x v
  have f : Fixed F (fun w : Sail.Survey F => (w.1.1.1.1.1,(w.2.2.2 0).1)) := by circuit
  have k := (paid_packet x v).seq (Mix.paid_armShelf b (fun i => (v i).size))
  exact (y.thenFixed f b).pair ((p.snd.snd.fst.pair k).pair
    ((y.thenFixed read_fixed b).pair p.snd.snd.snd))

end NR15.Flag.Aux.Vessel.Liner
