import NR15.Horizon.Issue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon

structure Prepared (u : Spec) (b c : Board) (D D' : Factors F) (t : Tape) (a₁ : Meter)
    (d : Split) (sens : Sensor F X) (x₀ : X) (δ : ℝ) (k : ℕ) (τ : ℝ) : Prop extends
      Frame u b c D D' t a₁ where
  rates : Rates u D' δ k τ
  division : Division b d
  layers : d.1 + 1 ≤ 10*scale u
  heap : (d.1+3)*tall u < 2^height u
  cap : (sens.width x₀:ℝ) ≤ τ
  diag : Diagonal b D d (sens.value x₀)

abbrev look (b c : Board) (a₁ : Meter) (j : ℕ) (z : Alight.Result) :=
  keep (part b c a₁ j) z.1
abbrev labels (b c : Board) (a₁ : Meter) (j : ℕ) (z : Alight.Result) (a : Tags) : Tags :=
  (expand b (look b c a₁ j z) a.1,z.2)
abbrev cache (u : Spec) (b c : Board) (a₁ : Meter) (j : ℕ) (D : Factors F) :=
  New.vectors u (part b c a₁ j) D (extent b)
abbrev extended (b c : Board) (a₁ : Meter) (j : ℕ) (d : Split) :=
  enlarged d (cutAt b a₁ j)

namespace Prepared
variable (g : Prepared u b c D D' t a₁ d sens x₀ δ k τ)
    (r₁ : j ≤ tests t + 1)
include g r₁

theorem eligible (w₁ : Archive b D a) (p₀ : Complete (part b c a₁ j) D' z) :
    Eligible u (look b c a₁ j z) D' (deck t a₁ j) (extended b c a₁ j d)
      (labels b c a₁ j z a) δ k τ (combine sens)
      (view x₀ (extent b) (part b c a₁ j) (cache u b c a₁ j D')) := by
  have m := (g.adds r₁).trim w₁.live p₀.live
  have s := g.rates.frame.scale
  refine ⟨⟨(g.actual r₁).fit.trim p₀.live,m.live,
    ((g.adds r₁).archive w₁ p₀).known,(g.fits r₁).trim p₀.live,g.actual_sum r₁,
    grown g.division m.extent_le m.cut,s,?_⟩, le_trans (min_le_right ..) g.count,
    g.layers,bounded g.division m.extent_le,g.rates,g.cap,
    joined m g.division g.diag (link (g.adds r₁) (g.actual r₁) p₀.live)⟩
  exact g.heap

theorem amount (a : Tags) (T : Caps) :
    let z := (desk u b c D' t a₁ d x₀,a,j)
    (billAt z:ℝ)+1 ≤ invoice u b (part b c a₁ j) D' (deck t a₁ j) T τ := by
  intro z
  refine le_trans ?_ (invoice_le g.rates (g.actual r₁) b (deck t a₁ j) T).1
  have h₁ := g.rates.frame.wide
  have h₂ := g.rates.frame.len
  have e := g.layers
  have y₁ := floor g.rates
  have m := (g.actual r₁).fit.bound
  have l := g.range r₁
  change cutAt b a₁ j ≤ tall u at m
  change ((↑(cutAt b a₁ j+(d.1+1)+(tall u+extent b)):ℝ)+1) ≤ _
  exact_mod_cast (by omega :
    cutAt b a₁ j + (d.1+1) + (tall u+extent b) + 1 ≤ 20*baseline u)

end Prepared
end Horizon

end NR15.Gate
