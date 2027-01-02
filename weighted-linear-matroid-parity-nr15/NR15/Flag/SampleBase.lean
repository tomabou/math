import NR15.Flag.ZonePresent
import NR15.Flag.StationLight
import NR15.Flag.MenuGiven
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {U : Set ℕ} {row : Ids}


open NR53.Phys NR53.Phys.Bands NR53.Front NR15.Tier
variable {y : Cabinet F} {p₀ : Level.Sound N y} {q : Fold.Slot y} {d : Bool}
    {Ψ : ℕ → Dual F (Fin N → F)} {G : Grid F}
namespace Sample

abbrev Docket (F : Type) :=
  (Sluice.Entry F × Page F × Bundle.Packet) × (Ids × Ids) × ℕ × ℕ

def sheet (x : Docket F × Grid F) : Sheet F :=
  (((x.1.1.1,x.1.2.2),x.1.2.1,first x.1.1.2.1,x.2),x.1.1.2.2)
def run (x : Docket F × Grid F) := commit (sheet x)
def successful (δ t : ℝ) (x : Docket F × Grid F) :=
  Mix.internal δ (ask (sheet x).1) t ∧ (Tile.cells (sheet x).1.2.1.2 (sheet x).2.1:ℝ) ≤ t

theorem paid_run {a : ι → Docket F × Grid F} (v : 0 < δ)
    (b : Budget T) (z : ∀ i, successful δ (T i) (a i)) :
    Paid F a (run ∘ a) T := by
  have w : Fixed F (@sheet F) := by
    have p := Fixed.var (X:=Docket F × Grid F) (F:=F)
    have q := p.fst.fst.snd.fst
    exact (((p.fst.fst.fst.pair p.fst.snd.snd).pair
      (p.fst.snd.fst.pair ((q.fst.snd.fst.fst.pair q.snd).pair p.snd))).pair
      p.fst.fst.snd.snd)
  exact (w.paid _ b).seq (paid_seal v (fun i => (z i).1) (fun i => (z i).2))

structure Valid (s : Fin N → ℤ) (uid : Fin N → ℕ) (K r : ℕ)
    (B : Node F N) (e : Stroke F N) (C : Node F N)
    (P : Page F) (l : ℕ) (row : Ids) : Prop where
  start : Ready s B
  step : Step s uid B e C
  covered : support B.list false ⊆ Zone.arms K r
  safe : Safe K r B e C
  away : ∀ i, uid i ∉ Zone.arms K r
  offer : Offers s uid B e P
  rows : Beam.Lists uid s false C.chart.dom row
  demand : e.demand ≤ l

namespace Valid
variable (w : Valid s uid K r B e C P l row)
include w

theorem protect : Protected K r 1 (endpoints B C) (Station.once e) := by
  refine ⟨w.covered,?_,?_⟩
  · intro t h
    obtain rfl : t = 0 := by omega
    exact w.safe
  intro t h a
  omega

theorem given : Given s uid B e C l row (first P) :=
  Menu.given (w.protect.control w.away) (show 0 < 1 by decide) w.start w.rows w.demand w.offer

end Valid
end Sample
end NR15.Flag.Aux.Station.Menu
