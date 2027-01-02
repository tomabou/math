import NR15.Flag.Parameters
import NR15.Flag.SummitOffer
import NR15.Flag.WarmChosen
import NR15.Flag.SparseInput
import NR15.Flag.DockCollect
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

abbrev wage (d : Market.Desk F) :=
  pairFee (d.t.read d.x).chosen (markedCost d.t.charge (d.t.read d.x).marks)
abbrev hue (d : Market.Desk F) := Front.paint d.n (world d).1.1

structure Port (v : Point c p d K) where
  Q : d.H → Tagged F (Fin d.n) (Fin d.t.pairs)
  V : Publication F d.n (Fin d.t.pairs)
  E : Pullback F d.n
  ψ : ℕ → Dual F (Fin d.n → F)
  reg : Registered d.q d.c Q
  agree : ∀ i, V 0 i = Q (d.R.ofAxis i)
  rem : Shadow.Remote (matrixForm d.source.alt) (E 0) d.R
  walk : Tide (world d) d.C d.τ Sum.inl (wage d) (hue d) V d.source.alt E 0
  real : Torch.Actual (profiled d v.table).sound E ψ

namespace Port
variable (v : Point c p d K)
theorem obtain_port : Nonempty (Port v) := by
  obtain ⟨Q,h⟩ := register d.q d.c
  obtain ⟨V,E,k,l,m⟩ := Calendar.tide h (safe_root d.q d.c d.opened.unique h)
    (large_private d) (Slice.start d.c.stack) d.source.alt
  obtain ⟨ψ,r⟩ := Torch.exists_rows m (profiled d v.table).sound
  exact ⟨⟨Q,V,E,ψ,h,k,l,m,r⟩⟩

def get : Port v := Classical.choice (obtain_port v)
variable {v} (a₀ : Port v)
abbrev r (_ : Port v) := profiled d v.table
abbrev base (a₀ : Port v) := a₀.r.sound
include a₀
theorem begins : Begins (world d) d.C d.τ Sum.inl (wage d) (hue d) a₀.V 0 := by
  intro g h y
  obtain ⟨U,H,b,D,R,p,t,P,T,z,q,r₀,_⟩ := a₀.walk.step g h y
  exact ⟨U,H,b,D,R,p,t,P,T,z,q,r₀⟩

theorem inc : Growing d.n (world d) 0 :=
  Calendar.growing a₀.reg (Slice.start d.c.stack) a₀.base
theorem full : Ridge.Complete a₀.base := a₀.walk.exact a₀.base v.broad a₀.inc

theorem choose (q : Fold.Slot (world d)) :
    ∃ i, Bottom.Worth a₀.base q i ∧ Bottom.select (mounted d K,q.val) = i.val :=
  Bottom.worthy a₀.r a₀.begins a₀.inc q

end Port
end NR15.Flag.Aux.Epoch
