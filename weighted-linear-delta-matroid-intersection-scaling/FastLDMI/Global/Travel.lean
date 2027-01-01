import FastLDMI.Global.Motion

/-! # Semantic contracts for the physical width and motion algorithms -/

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

variable [DecidableEq W]

/-- All runtime fields in these tests are scalars, tables and
their references, including a single input vector of incident bounds. -/
structure Motion.Widths (p : Motion T I K W) (data : Data T I)
    (order : List W) (N u κ : ℕ) : Prop where
  sizes_det : p.sizes.Deterministic
  trial_det : ∀ z, (p.trial z).Deterministic
  individual_det : p.individual.Deterministic
  sizes : ∀ {B : Numeric.Tree T W} {D : SiteGrid T I W} {l : Finset T},
    B.Ready l → Grid (twice B) l D →
    ∃ s, Scaling.Task.Under p.sizes (B,D,l) s (κ*N*data.M*data.M) ∧
      B.Light l data.M s ∧
      ∀ P, B.Selection l data.M s .individual P → picked data.M B D l P
  trial : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y z f P},
    Numeric.Valid A α B y → Actual A α y f → Low data.M B D y z f →
    Query data B y P false z.cap →
    ∃ a t, p.trial z (scene B D (display y f) α P,B.limit z.cap order) a t ∧
      B.Width y.chart P false (B.limit z.cap order) a ∧
      ∀ i ∈ P, t ≤ κ*N*data.M*breadth data.M u z (a i)
  individual : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y f P},
    Numeric.Valid A α B y → Actual A α y f → Clean f → Plain data.M B D y f.tree →
    Query data B y P true none → picked data.M B D y.chart.live P →
    ∃ a, Scaling.Task.Under p.individual
        (scene B D (display y f) α P,B.limit none order) a (κ*N*data.M*N) ∧
      B.Width y.chart P true (B.limit none order) a

structure Motion.Moves (p : Motion T I K W) (data : Data T I)
    (order : List W) (N u κ : ℕ) : Prop where
  low_det : ∀ z, (p.low z).Deterministic
  high_det : p.high.Deterministic
  advance_det : p.advance.Deterministic
  low : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y z f P a},
    Numeric.Valid A α B y → Actual A α y f → Low data.M B D y z f →
    Query data B y P false z.cap → B.Width y.chart P false (B.limit z.cap order) a →
    ∃ U' D' t, p.low z (scene B D (display y f) α P,a) (U',D') t ∧
      Ground (B.shorten a) D' (y.raise (B.prices a)) U' ∧
      Tier.Normal data.M f.bank All U' ∧
      (z.marked = true → Tier.Rewrite.Certified A f.saved y.chart.live
        (y.raise (B.prices a)).chart.price (Tier.weight α y.marks) f.bank U') ∧
      (z.marked = false → Ordinary (y.raise (B.prices a)) U') ∧
      ∀ i ∈ P, t ≤ κ*N*data.M*breadth data.M u z (a i)
  high : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G P a},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U → FullTable y U G →
    Query data B y P false (some 1) →
    B.Width y.chart P false (B.limit (some 1) order) a →
    ∃ U' D' G', Scaling.Task.Under p.high
        (scene B D (display y (Panel.ordinary y U)) α P,G,a)
        ((U',D'),G') (κ*N*data.M*data.M) ∧
      Base (B.shorten a) D' (y.raise (B.prices a)) U' ∧
      FullTable (y.raise (B.prices a)) U' G' ∧ Shift data.M U U' 2
  advance : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y f P a},
    Numeric.Valid A α B y → Actual A α y f → Clean f → Plain data.M B D y f.tree →
    Query data B y P true none → picked data.M B D y.chart.live P →
    B.Width y.chart P true (B.limit none order) a →
    ∃ U' D', Scaling.Task.Under p.advance
        (scene B D (display y f) α P,a) (U',D') (κ*N*data.M*N) ∧
      Plain data.M (B.shorten a) D' (y.raise (B.prices a)) U' ∧
      (128*data.M < y.chart.live.card → Shift data.M f.tree U' 0)

end
end FastLDMI.Global
