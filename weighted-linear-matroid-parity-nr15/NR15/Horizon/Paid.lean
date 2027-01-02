import NR15.Horizon.Ready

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
variable {g : Prepared u b c D D' t a₁ d sens x₀ δ k τ}
  {r₁ : j ≤ tests t + 1} {w₁ : Archive b D a}
  {p₀ : Complete (part b c a₁ j) D' z}
abbrev report (b c : Board) (D : Factors F) (a₁ : Meter) (j : ℕ) (z : Alight.Result)
    (r : Response) (u : Spec) : Report F :=
  (r,(cutAt b a₁ j,z.1),z.2,cache u b c a₁ j D)
abbrev next (u : Spec) (b : Board) (a : Tags) (r : Response) : Tags :=
  (restore u b r.2,a.2)
abbrev Trial (g : Prepared u b c D D' t a₁ d sens x₀ δ k τ) (r₁ : j ≤ tests t + 1)
    (w₁ : Archive b D a) (p₀ : Complete (part b c a₁ j) D' z)
    (T : Caps) (P : Finset ℕ) (i : ℕ) (r : Response) :=
  Ruled (g.eligible r₁ w₁ p₀).design T P i r

theorem Prepared.once (g : Prepared u b c D D' t a₁ d sens x₀ δ k τ) (r₁ : j ≤ tests t + 1)
    (w₁ : Archive b D a) (y₁ : 0 < δ) :
    ∃ z, ∃ (p₀ : Complete (part b c a₁ j) D' z), ∃ T P i r,
      Trial g r₁ w₁ p₀ T P i r ∧
      issue sens k y₁ (desk u b c D' t a₁ d x₀,a,j)
        (report b c D' a₁ j z r u,next u b a r)
        (invoice u b (part b c a₁ j) D' (deck t a₁ j) T τ) := by
  have y := g.adds r₁
  obtain ⟨z,m,e⟩ := (g.actual r₁).run g.rates (y.cut.le.trans y.sources_le) y.extent_le (y.passed w₁)
  obtain ⟨T,P,i,r,f,h⟩ := Gather.verified (g.eligible r₁ w₁ m) y₁
  have l := invoice_le g.rates (g.actual r₁) b (deck t a₁ j) T
  exact ⟨z,m,T,P,i,r,f,g.amount r₁ a T,_,r,_,_,e,l.2.1,h,l.2.2,rfl,rfl⟩

theorem Trial.fail (v : Trial g r₁ w₁ p₀ T P 0 r₀) :
    Archive b D (next u b a r₀) ∧
    value u b D (next u b a r₀).1 + WP.volume T (span u) ≤
      value u b D a.1 + 3 * credit u a₁ j := by
  have e := (g.adds r₁).trim w₁.live p₀.live
  obtain ⟨m,l⟩ := Ruled.shrink v (Crop.shrinks e w₁.live)
  have z₁ := (g.toFrame.failed r₁ p₀.live v.1 rfl).1
  have r := rebate l g.rates.frame.big
  rw [z₁,empty_inter,card_empty,mul_zero,zero_mul,add_zero] at r
  have s := past w₁ (g.adds r₁) (g.actual r₁) p₀ g.rates.frame.short
  have y := g.due r₁
  change WP.volume T (span u) + rent u b _ ≤ rent u _ _ + _ at r
  refine ⟨⟨w₁.live,m,w₁.recorded⟩,?_⟩
  dsimp only [value,next,look,labels] at r s ⊢
  have old : bank (short u) b D ≤ bank (short u) (look b c a₁ j z) D' := by
    unfold bank
    exact le_trans (le_of_eq (sum_congr rfl (fun i h => (e.credit_eq w₁.live (sites_col h)).symm)))
      (sum_le_sum_of_subset (by rw [look,e.depart];exact subset_union_left))
  unfold look at old
  omega
end Horizon

end NR15.Gate
