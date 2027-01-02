import NR15.Flag.ArchivePrune
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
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
namespace Prune
variable (y : Prune u a K') (ρ : Table F)

def next : Cycle c p e := ⟨K',y.w,y.D,advance p a K' u.x.L,y.s⟩
def moved := Recycling.fill (Recycling.call (world d) (world e) a.log y.Y.1)
def locations := Dock.active (total p) a.log.1 y.lane
def prior (_y : Prune u a K') := Win.Change.past (world d) (world e) a.log u.Z

theorem layout_next : (y.g.retain u.D).describes 0 y.moved :=
  y.g.moved u.x.B.full y.D.full u.D le_rfl y.keys

theorem inserted (h : Shifted a y.probes y.table ρ) :
    Dock.Inserted (y.g.retain u.D) y.locations ρ (a.L ∘ y.probes) :=
  y.layout.inserted (y.g.maps u.D y.keys) y.layout_next h

def began (v : Archive ok pos c p e) := Ridge.base u.x.B.base v.x.B.base a.log a.σ
def spent (v : Archive ok pos c p e) := v.D.spent (began (u:=u) (a:=a) v)
def price (v : Archive ok pos c p e) := v.D.budget (c+1) (began (u:=u) (a:=a) v)

def added (v : Archive ok pos c p e) :=
  v.x.K = K' ∧ v.x.L = advance p a K' u.x.L ∧
  u.asset + u.burned a + spent (u:=u) (a:=a) v ≤ v.asset + allowance p a ∧
  Sweep.fly false (Sweep.advance J δ)
    (Sparse.depart (y.next.forward ok pos u.Z.1.2.1 y.prior y.moved y.locations ρ))
    (Sparse.output v.Z) (price (u:=u) (a:=a) v)

theorem obtain_added (h : Shifted a y.probes y.table ρ) :
    ∃ v : Archive ok pos c p e, y.added ρ v := by
  have b : SupplyAll (y.g.retain u.D) u.Z.1.2.1 y.prior (y.g.Echo u.D) :=
    y.g.supply u.D u.x.B.full y.D.full y.x.map
  obtain ⟨Y,D,r,j,g⟩ := y.next.launch ok pos u.Z.1.2.1 y.prior y.moved y.locations ρ
    u.tags (y.inserted ρ h) y.layout_next b
  exact ⟨⟨y.next,Y,D,r⟩,rfl,rfl,gained u.D y.g y.x D j,g⟩
end Prune
end NR15.Flag.Aux.Epoch
