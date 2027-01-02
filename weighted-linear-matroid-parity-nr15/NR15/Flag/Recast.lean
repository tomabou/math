import NR15.Flag.ZoneProtect
import NR15.Flag.StationUnit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h₀ K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}



variable {B' : Node F N}

structure EqualIn (B B' : Node F N) : Prop where
  dom : B.chart.dom = B'.chart.dom
  rel : B.chart.Agrees B'.chart
  list : B.list = B'.list
  arms : B.arms = B'.arms
  base : B.base = B'.base

namespace EqualIn
variable (h : EqualIn B B')
include h
theorem step (w : Step s uid B' e C) : Step s uid B e C := by
  refine ⟨h.rel.trans w.nested,w.colored,w.phase,w.output,h.base.trans_le w.up,
    ?_,?_,w.side,w.existsAt,?_,?_⟩
  · rw [h.list,h.base];exact w.law
  · rw [h.list];exact w.permanent
  · rw [h.dom];exact w.fresh
  rw [h.list,h.arms]
  exact w.acts

theorem safe (w : Safe K r B' e C) : Safe K r B e C := by
  refine ⟨w.old,w.active,w.pin,w.side,w.links,?_⟩
  rw [h.base]
  exact w.pairs

theorem offers (w : Offers s uid B' e P) : Offers s uid B e P := by
  refine ⟨?_,w.pairs,?_⟩
  · rw [h.dom];exact w.links
  rw [h.dom];exact w.origin

theorem joined {d : Stroke F N} (w : Joined B' d e) : Joined B d e := by
  refine ⟨w.lt,?_⟩
  rw [h.dom];exact w.links

theorem direct_eq (Z : Beam.Surface F N) :
    direct s uid Z B = direct s uid Z B' := by
  unfold direct
  rw [h.list,h.arms]

end EqualIn
end NR15.Flag.Aux.Station.Menu
