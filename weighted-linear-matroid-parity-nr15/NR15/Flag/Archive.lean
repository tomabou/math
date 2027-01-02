import NR15.Flag.SeasonSeed
import NR15.Flag.Allowance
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

structure Cycle (c : ℕ) (p : Size) (d : Market.Desk F) where
  K : Grid F
  v : Point c p d K
  B : Port v
  L : Labels
  s : Session B L

abbrev Cycle.scene (x : Cycle c p d) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) :=
  x.s.scene ok pos

abbrev State (F : Type) := Labels × Sweep.Output F

def Archive (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
    (c : ℕ) (p : Size) (d : Market.Desk F) :=
  Σ x : Cycle c p d, Σ Z : Sweep.Output F, {_D : Win.Ledger (x.scene ok pos) Z //
    Identifies (x.scene ok pos).a Z.1.2.1 (total p)}

namespace Archive
variable (u : Archive ok pos c p d)
def x : Cycle c p d := u.1
def Z : Sweep.Output F := u.2.1
def D : Win.Ledger (u.x.scene ok pos) u.Z := u.2.2.val
theorem tags : Identifies (u.x.scene ok pos).a u.Z.1.2.1 (total p) := u.2.2.property
def out : State F := (u.x.L,Sparse.output u.Z)
def asset := u.D.asset
theorem limited : u.asset ≤ Parameters.capital c p := bounded u.D

end Archive

abbrev Joint (d e : Market.Desk F) (a : Change d e) (x : Cycle c p d)
    (y : Cycle c p e) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) :=
  Win.Change (x.scene ok pos) (y.scene ok pos) a.log a.hit a.σ a.L

def build (e : Win.Scene F d.n d.t.pairs (world d))
    (M : Ramp.Rack.ListAt) (active : Mem ℕ) (ρ : Aux.Table F) :=
  Dock.collect (e.shelf M,Dock.chart e active,ρ,board d)

namespace Cycle
variable (x : Cycle c p d) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
    (T : TagTree.Array) (u : Sweep.Past F) (M : Ramp.Rack.ListAt) (active : Mem ℕ) (ρ : Aux.Table F)

def forward :=
  let s := x.scene ok pos
  s.depart false u (paper p d x.K T,M,build (d:=d) s M active ρ)

set_option maxHeartbeats 550000 in
theorem launch {P : ∀ q, Receipt (x.scene ok pos) q → Prop}
    {d₀ : Contour (x.scene ok pos)} {z : ℕ → Fin d.n → F}
    (h : Identifies (x.scene ok pos).a T (total p))
    (g : Dock.Inserted d₀ active ρ z) (m : d₀.describes 0 M)
    (b : SupplyAll d₀ T u P) :
    ∃ (Y : Sweep.Output F) (D : Win.Ledger (x.scene ok pos) Y),
      Identifies (x.scene ok pos).a Y.1.2.1 (total p) ∧
      (∀ q r, P q (D.book q r)) ∧
      Sweep.fly false (Sweep.advance J δ)
        (Sparse.depart (x.forward ok pos T u M active ρ))
        (Sparse.output Y) (D.budget (c+1) d₀.b) := by
  let t := x.scene ok pos
  have h' : Identifies t.a T d.t.pairs := fun i y => h i (y.trans_le x.v.pairs)
  have l := t.first_edition d₀ P (paper p d x.K T) h' (trials x.s ok pos T)
  obtain ⟨Y,D,r,j,m⟩ := Win.Scene.launch_all b l m (g.full (board_eq d) m)
  refine ⟨Y,D,h.grow r ((show total p ≤ Zone.span (total p) by unfold Zone.span;omega).trans
    (Zone.lower _ _ _)),j,?_⟩
  obtain ⟨y,v,k,hh⟩ := Sparse.fly false (Sparse.forward J δ) m
  exact ⟨y,v,k,hh.trans (D.writing x.v.toSized.pos x.v.charge d₀.cache.bound)⟩

end Cycle
end NR15.Flag.Aux.Epoch
