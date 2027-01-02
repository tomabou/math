import NR15.Flag.Archive
import NR15.Flag.SeasonSeed
import NR15.Flag.Allowance
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
def noneAt (F : Type) [Field F] [DecidableEq F] : Sweep.Past F := ((0,0),0,0,(blank F).2.2.2)

def leaves (n : ℕ) := tab (TagTree.leaf 0) n TagTree.leaf
namespace Archive
def newly (u : Archive ok pos c p d) (K : Grid F) :=
  u.x.K = K ∧ u.x.L = stamps p d K ∧
  Sweep.fly false (Sweep.advance J δ)
    (Sparse.depart (u.x.forward ok pos (leaves (total p)) (noneAt F) Flock.clear 0 (vacant F)))
    (Sparse.output u.Z)
    (Parameters.scalar δ c p * ((Parameters.service p + u.asset : ℕ):ℝ))

variable (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
theorem obtain_new (v : Point c p d K) :
    ∃ u : Archive ok pos c p d, u.newly K := by
  obtain ⟨s,h,m⟩ := Session.first (Port.get v)
  let x : Cycle c p d := ⟨K,v,Port.get v,stamps p d K,s⟩
  let t := x.scene ok pos
  have b : SupplyAll t.empty (leaves (total p)) (noneAt F) (fun _ _ => True) :=
    t.opens_all _ m h (fun _ => rfl)
  obtain ⟨Y,D,r,_,g⟩ := x.launch ok pos (leaves (total p)) (noneAt F) Flock.clear 0 (vacant F)
    (fun _ h => tab_in _ _ h) (stored t) (begins t) b
  exact ⟨⟨x,Y,D,r⟩,rfl,rfl,g⟩

end Archive
end NR15.Flag.Aux.Epoch

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Archive
variable (u) (a : Change d e)

def memory : Sweep.Past F :=
  (Ridge.erase (world d) (world e) a.log,0,0,u.Z.1.2.2.2)

def backward :=
  (u.x.scene ok pos).depart true (u.memory a) u.Z

def burned := u.D.spent (Ridge.cut u.x.B.base a.log)
def cost := u.D.budget (c+1) (Ridge.cut u.x.B.base a.log)

end Archive

set_option genSizeOf false in
structure Prune (u : Archive ok pos c p d) (a : Change d e) (K' : Grid F) where
  w : Point c p e K'
  x : a.Valid
  D : Port w
  s : Session D (advance p a K' u.x.L)
  g : Win.Change (u.x.scene ok pos) (s.scene ok pos) a.log a.hit a.σ a.L
  Y : Cargo F
  keys : (u.D.keep g.old_cache).describes 0 Y.1
  grid : (u.D.keep g.old_cache).valid 0 Y.2
  swept : Sweep.fly true (Sweep.undo δ) (Sparse.depart (u.backward a))
    (Sparse.dossier u.Z.1,Y) (u.cost a)

namespace Prune
theorem obtain_prune (u : Archive ok pos c p d) (x : a.Valid) (w : Point c p e K') :
    Nonempty (Prune u a K') := by
  let D := Port.get w
  obtain ⟨s,g⟩ := u.x.s.moved ok pos x D
  obtain ⟨Y,m,t,h⟩ := u.D.erase (prior:=u.memory a) g.old_cache
    (fun q _ => (Ridge.erased u.x.B.base D.base u.x.B.inc x.retained u.x.B.full D.full q).symm)
  refine ⟨⟨w,x,D,s,g,Y,m,t,?_⟩⟩
  obtain ⟨z,t,l,k⟩ := Sparse.fly true (Sparse.back δ) h
  exact ⟨z,t,l,k.trans (u.D.erasing u.x.v.toSized.pos u.x.v.charge g.old_cache.bound)⟩

variable (y : Prune u a K')
def lane := Win.Change.lane (world d) (world e) a.log (u.x.scene ok pos) y.Y.1
theorem layout : Dock.Layout (u.D.keep y.g.old_cache) y.lane := y.g.layout u.D u.x.B.full y.D.full y.keys
def probes := y.layout.value
def table := Dock.print (Dock.job (u.x.scene ok pos) y.lane y.Y.2)

theorem stored : Aux.Stored d.C (dark d) y.probes y.table :=
  y.layout.stored y.keys y.grid (y.g.color u.D y.keys)

theorem supported : Aux.Supported y.table y.probes a.held := by
  intro i h j t
  have r : a.saved j := y.layout.kept (G:=y.Y.2) (y.g.supported u.D y.x.map) _ h _ t
  obtain ⟨k,p⟩ := Change.ordinary_leg (a:=a) u.x.B.base r
  exact ⟨⟨k,p.symm⟩,y.x.retained.safe _ r⟩

theorem sizes :
    Aux.width y.table ≤ 2*Parameters.spread c p*total p ∧
    Aux.height y.table ≤ Parameters.spread c p*rank p := by
  let u₀ := Dock.shipment (u.x.scene ok pos) (Ridge.erase (world d) (world e) a.log).2 y.Y.1
  have b := Dock.limits (Dock.manifest u₀)
  have l : (Dock.manifest u₀).2.1 ≤ Parameters.spread c p*rank p :=
    Dock.cost y.keys _ true
  have r : (Dock.manifest u₀).1.1 ≤ Parameters.spread c p*total p :=
    Dock.cost y.keys _ false
  refine ⟨b.2.trans ?_,b.1.trans l⟩
  rw [Nat.mul_assoc,two_mul]
  exact Nat.add_le_add (l.trans (Nat.mul_le_mul_left _ u.x.v.rows)) r

theorem printed (h : 2*Parameters.spread c p ≤ factor k (total p)) :
    Printed k p a y.probes y.table :=
  ⟨y.stored,y.supported,y.sizes.1.trans ((Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_comm ..)),
    y.sizes.2.trans ((Nat.mul_le_mul_right _ (show Parameters.spread c p ≤ factor k (total p)
      by omega)).trans_eq (Nat.mul_comm ..))⟩

end Prune
end NR15.Flag.Aux.Epoch
