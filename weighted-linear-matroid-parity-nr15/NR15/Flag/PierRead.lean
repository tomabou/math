import NR15.Flag.PierNames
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
open NR15.Flag.Ordered.Bottom.Pass
namespace Machine
def shelf (X : State F) : Pier.Shelf := (X.2.1.1,X.2.1.2.1)
def reader : Reader F := fun p d K X G =>
  Pier.offer (mounted d K) (shelf X) (labels p d) (flags (counter d G (mounted d K)))
    d.n (Bottom.Pass.Harbor.dark d) X.2.2.2
theorem change {n m : ℕ} {x : Cabinet F} {p p' : Level.Sound n x}
    {V : Publication F n (Fin m)} {s : Fin n → ℤ} {M : Fold.Panel F} {W : Pier.Shelf}
    {E : (Fin n → F) →ₗ[F] (Fin n → F)} {Y : Mix.Reg F n} {ξ : Mem ℕ}
    (g : Pier.Library p V s M W E Y ξ) (M' : Fold.Panel F) :
    Pier.Library p' V s M' W E Y ξ := ⟨g.leaves,g.all,g.rows⟩

theorem record (u : Archive ok pos c p d) (h : Point c p d K) :
    Pier.Library (profiled d h.table).sound u.x.B.V (hue d) (mounted d K) (shelf u.out)
      (u.x.B.E 0) (u.D.data.lot (u.x.scene ok pos).duration) (labels p d) := by
  exact change (p':=(profiled d h.table).sound) (Pier.library u.D) (mounted d K)

theorem read : open_book ok pos c (reader (F:=F)) := by
  intro p d K X G h t
  obtain ⟨u,rfl⟩ := t
  have z := record u h
  have r := profiled d h.table
  have s := safe_root d.q d.c d.opened.unique u.x.B.reg
  obtain ⟨b,θ,ψ,g,v⟩ := Pier.common r d.c.stack u.x.B.reg s u.x.B.agree z
  have w := valid r d.c.stack u.x.B.agree g
  have e := Pier.stored r d.c.stack u.x.B.reg u.x.B.agree g z v (flagged d G r)
    u.x.B.rem u.D.ready
  exact ⟨d.combine G u.x.B.reg w e (fun _ => Iff.rfl),⟨rfl,rfl,rfl⟩,rfl⟩

end Machine
end NR15.Flag.Aux.Epoch
