import NR53.UncutThinSend
import NR53.UncutThinExact
import NR53.StackTime
import NR53.InitLabPeriodOne
import NR53.BranchedMove
import NR53.InitLabPeriodMotionDepth
import NR53.TieLabStockPiles
import NR53.TieLabStockAccess

/-! Carry a second stack without matrix payloads through one primitive tick. Every pushed cell and every popped cell is updated in both copies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Front Phys
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {m n H N d D t rank : ℕ}
  {y : Cabinet F}
namespace Bound

abbrev Duplex (F : Type) := Cabinet F × Cabinet F

def twin (x : Cabinet F) : Duplex F := (x,Uncut.thin x)

theorem fixed_unplug : Fixed F (Uncut.unplug (F:=F)) := by
  let a := Fixed.var (F:=F) (X:=MapData F)
  exact (a.fst.fst.pair (a.fst.snd.fst.pair
    ((Fixed.lit 0).empty.empty.pair a.fst.snd.snd.snd))).pair a.snd

theorem paid_thin_hop (x : ι → Cabinet F) :
    Paid F (twin ∘ x) (fun i => Uncut.thin (hopBack (x i)))
      (fun i => visitTime (x i).1) := by
  let T := fun i => visitTime (x i).1
  have a : Budget T := fun i => (aspect_bound _).trans (smaller _)
  have w : ∀ i, ((x i).1.1.1.1.1.1:ℝ) ≤ T i :=
    fun i => (aspect_box _).2.1.trans (smaller _)
  have v := (paid_arm x).seq ((travel_cost _).mono (fun i => smaller (x i).1))
  have k := v.fst.thenFixed fixed_unplug a
  have u := Paid.input (F:=F) (a:=twin ∘ x) (T:=T)
  let mid := fun i => Uncut.forward (Uncut.thin (x i)) (Uncut.unplug (contact (x i)))
    (elapsed (x i))
  have f : Paid F (twin ∘ x) mid T :=
    (u.snd.pair (u.fst.seq (k.pair v.snd))).seq
      (Uncut.forward_paid (x:=Uncut.thin ∘ x) (b:=fun i => Uncut.unplug (contact (x i)))
        (d:=fun i => elapsed (x i)) a w)
  exact (f.seq (Uncut.backward_paid (w:=mid) a w)).congr (fun i => Uncut.round_exact _)

theorem paid_dual_tick (x : ι → Cabinet F) :
    Paid F (twin ∘ x) (fun i => twin (tick (x i)))
      (fun i => visitTime (x i).1) := by
  have h : Budget (fun i => visitTime (x i).1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have u := Paid.input (F:=F) (a:=twin ∘ x) (T:=fun i => visitTime (x i).1)
  have v := Fixed.var (F:=F) (X:=Duplex F × Cabinet F)
  have test := v.fst.fst.fst.fst.snd.snd.fst.eq (.num 0)
  have d := (u.pair (paid_thin_hop x)).thenFixed (test.by_test v.fst.snd v.snd) h
  refine (u.fst.seq (paid_tick x)).pair (d.congr ?_)
  intro i
  change (if (x i).1.1.2.2.1 = 0 then Uncut.thin (x i)
    else Uncut.thin (hopBack (x i))) = Uncut.thin (tick (x i))
  rw [tick]
  split <;> rfl

/-! Both stacks follow the same number of primitive iterations, computed once by the ordinary controller on the complete cabinet. -/
set_option maxHeartbeats 250000 in
theorem paired_loop {X Y : Type} (x : ι → X) (n : ι → ℕ) (f : X → X) (g : X → Y)
    (u : X → ℝ) (hu : Budget (u ∘ x)) (ht : Budget T)
    (c : Paid F (g ∘ x) n T)
    (k : ∀ i, (n i:ℝ) * u (x i) ≤ T i)
    (a : ∀ z j, u (f^[j] z) = u z)
    (q : ∀ y : Tick n → X, Paid F (g ∘ y)
      (fun j => g (f (y j))) (fun j => u (y j))) :
    Paid F (g ∘ x) (fun i => g (f^[n i] (x i))) T := by
  let s := fun i j => g (f^[j] (x i))
  refine Paid.loop (s:=s) (n:=n) (a:=g ∘ x) ht hu 1
    (fun i => by simpa using k i) c Paid.input ?_
  let y := fun t : Tick n => f^[t.2.val] (x t.1)
  have p := (q y).mono (U:=fun t => u (x t.1)) (fun t => (a (x t.1) t.2.val).le)
  refine Paid.input.snd.seq (p.congr ?_)
  intro t
  exact congrArg g (Function.iterate_succ_apply' f t.2.val (x t.1)).symm

set_option maxHeartbeats 300000 in
theorem paid_dual_run (x : ι → Cabinet F) :
    Paid F (twin ∘ x) (fun i => twin (conclude (x i)))
      (fun i => stackTime (x i)) := by
  have u : Budget (fun i => visitTime (x i).1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have h : Budget (fun i => stackTime (x i)) := fun i => (u i).trans (costs_at_least _)
  have c := paid_checks x h
  have z := Paid.input (F:=F) (a:=twin ∘ x) (T:=fun i => stackTime (x i))
  exact paired_loop x (fun i => checks (x i)) tick twin (fun a => visitTime a.1)
    u h (z.fst.seq c) (fun _ => le_rfl) same_trace paid_dual_tick

end Bound
end

/-! Run and reset one whole numerical unit. Only headers of the thin cabinet are replaced at the initial and final endpoints. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {m n H N d D t rank : ℕ}
  {y : Cabinet F} {z : Depot F}
namespace Bound

abbrev DualDepot (F : Type) := Depot F × Cabinet F

def atDepot (z : Depot F) : DualDepot F := (z,Uncut.thin (Branched.start z 0))

theorem fixed_arm : Fixed F (fun y : DualDepot F =>
    (Branched.start y.1 1,Uncut.thinPacket (Branched.start y.1 1).1,y.2.2)) := by
  let a := Fixed.var (F:=F) (X:=DualDepot F)
  have f := (a.fst.pair (.num 1)).seq Branched.fixed_start
  exact f.pair ((f.fst.seq Uncut.thin_packet).pair a.snd.snd)

theorem fixed_closed : Fixed F (fun y : DualDepot F =>
    (y.1,Uncut.thinPacket (Branched.start y.1 0).1,y.2.2)) := by
  let a := Fixed.var (F:=F) (X:=DualDepot F)
  have f := (a.fst.pair (.num 0)).seq Branched.fixed_start
  exact a.fst.pair ((f.fst.seq Uncut.thin_packet).pair a.snd.snd)

set_option maxHeartbeats 910000 in
theorem paid_depot (z : ι → Depot F) :
    Paid F (atDepot ∘ z) (fun i => atDepot (moved (z i) 1))
      (fun i => movePrice (z i).1.1.1.1.1 (z i).1.1.1.1.2) := by
  let x := fun i => Branched.start (z i) 1
  let T := fun i => movePrice (z i).1.1.1.1.1 (z i).1.1.1.1.2
  have h : Budget T := fun i => (visit_bound _).1.trans
    ((costs_at_least (x i)).trans (one_price _))
  have a : Paid F (atDepot ∘ z) (twin ∘ x) T :=
    fixed_arm.paid (atDepot ∘ z) h
  have r := a.seq ((paid_dual_run x).mono (fun i => one_price _))
  have size (i) : aspect (conclude (x i)).1.1.1.1 ≤ T i := by
    apply le_trans (smaller (conclude (x i)).1)
    rw [conclude,same_trace]
    exact (costs_at_least _).trans (one_price _)
  have v := Paid.input (F:=F) (a:=atDepot ∘ z) (T:=T)
  let edge := fun i => conclude (x i)
  have close := (r.fst.pair v.fst.fst.snd).seq
    (paid_close h (x:=edge) (fun i => (aspect_box _).2.1.trans (size i)))
  exact (close.pair r.snd).thenFixed fixed_closed h

end Bound
end

end

/-! Runtime memory for one middle period. The extra copy of the thin stacks is carried across the walk so that no stale cell ever needs to be scanned. -/
section
open Front Phys Restitch Ordinary Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {m n H N d D t rank : ℕ}
  {y : Cabinet F} {z : Depot F} {b : Addr}
namespace Bound

abbrev Kit (F : Type) := (ℕ × Depot F) × Stock F × Slim.Start F × Addr × Tableau F

abbrev Exchange (F : Type) := Kit F × Stock.Context F × Cabinet F × Cabinet F

namespace Kit
variable (a : Kit F)

abbrev tick := a.1.1
abbrev depot := a.1.2
abbrev stock := a.2.1
abbrev saved := a.2.2.1
abbrev addr := a.2.2.2.1
abbrev table := a.2.2.2.2
def sheet := Branched.start a.depot 0

def render : Exchange F :=
  (a,(Bottom.refresh (a.stock.strip a.sheet) a.table,a.addr,Bottom.names a.sheet),
    Uncut.thin a.sheet,Uncut.thin (a.stock.strip a.sheet))

def next : Kit F := ((a.tick+2,moved a.depot 1),a.2)

def package (t : ℕ) (z : Depot F) (c : Stock F) (s : Slim.Start F)
    (b : Addr) (Y : Tableau F) : Kit F :=
  ((t,z),Stock.noBook c,s,b,Y)

theorem next_package (t : ℕ) (z : Depot F) (c : Stock F) (s : Slim.Start F)
    (b : Addr) (Y : Tableau F) :
    (package t z c s b Y).next = package (t+2) (moved z 1) c s b Y := rfl

def box : Kit F × Cabinet F := (a,Uncut.thin a.sheet)

end Kit

end Bound
end

end NR53.Branched.Rescan.Period
