import FastLDMI.Global.High
import FastLDMI.Tier.Lower.Budget

/-! # Physical width, metric and movement interfaces -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

/-- Data supplied unchanged to a width trial or a price movement. -/
structure Scene (T I K W : Type) where
  tree : Numeric.Tree T W
  grid : MatrixD (Axes T I) W
  live : Memory T I K
  digits : I → ℤ
  chosen : Finset W

def scene (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W)
    (x : Memory T I K) (α : I → ℤ) (P : Finset W) : Scene T I K W :=
  ⟨B,D,x,α,P⟩

abbrev SiteGrid (T I W : Type) := MatrixD (Axes T I) W
abbrev Moved (T I K W : Type) := Store (Axes T I) K × SiteGrid T I W

structure Ground (B : Numeric.Tree T W) (D : SiteGrid T I W)
    (y : Face T I K) (U : Store (Axes T I) K) : Prop where
  grid : Grid (twice B) y.chart.live D
  located : (site (K:=K) (twice B) D).accepts U

def picked [DecidableEq W] (M : ℕ) (B : Numeric.Tree T W) (D : SiteGrid T I W)
    (l : Finset T) (P : Finset W) : Prop :=
  128*M < l.card → ∀ j ∈ P, Distance.size B D j ≤ M

def limitRows (M : ℕ) (l : Finset T) (I : Type) [Fintype I] :=
  if 128*M < l.card then allRows T I else M

structure Plain (M : ℕ) (B : Numeric.Tree T W) (D : SiteGrid T I W)
    (y : Face T I K) (U : Store (Axes T I) K) extends Ground B D y U : Prop where
  ordinary : Ordinary y U
  normal : Tier.Normal (limitRows M y.chart.live I) .empty All U

structure Low (M : ℕ) (B : Numeric.Tree T W) (D : SiteGrid T I W)
    (y : Face T I K) (z : Zone) (f : Tier.Install.Snapshot T I K)
    extends Ground B D y f.tree : Prop where
  low : z.high = false
  small : y.chart.live.card ≤ 128*M
  normal : Tier.Normal M f.bank All f.tree
  prepared : Lower.Prepared z f
  clean : z.marked = false → Clean f

structure Motion (T I K W : Type) where
  sizes : Scaling.Task (Numeric.Tree T W × SiteGrid T I W × Finset T) (W → ℕ)
  trial : Zone → Scaling.Task (Scene T I K W × (W → Option ℕ)) (W → ℕ)
  individual : Scaling.Task (Scene T I K W × (W → Option ℕ)) (W → ℕ)
  low : Zone → Scaling.Task (Scene T I K W × (W → ℕ)) (Moved T I K W)
  high : Scaling.Task (Scene T I K W × Square T I K × (W → ℕ))
    (Moved T I K W × Square T I K)
  advance : Scaling.Task (Scene T I K W × (W → ℕ)) (Moved T I K W)

end
end FastLDMI.Global
