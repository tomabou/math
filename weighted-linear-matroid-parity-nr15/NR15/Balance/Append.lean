import NR15.Balance.Compose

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


structure RawAdds (b : Board) (D : Factors F) (c : Board) (D' : Factors F) : Prop where
  sub : rows b ⊆ rows c
  cut : sources c = sources b
  low : ∀ i ∈ rows c, i < extent b → i ∈ rows b
  extent_le : extent b ≤ extent c
  sources_le : sources b ≤ extent b
  firm : Firm c D'
  output : ∀ i ∈ rows b, hue c i = hue b i
  input : ∀ i ∈ cols b, ink c i = ink b i
  copies : ∀ i ∈ cols b, ∀ j ∈ cols b, family c i = family c j ↔ family b i = family b j
  fresh : ∀ i ∈ cols b, ∀ j ∈ cols c, j ∉ cols b → family c i ≠ family c j
  values : ∀ j ∈ cols b, ∀ i ∈ rows b, axis c D' j i = axis b D j i

theorem Alight.Firm.trim (g : Firm c D') (z : Settled c D' mask) : Legal (keep c mask) D' := by
  refine ⟨z.live,?_,?_⟩
  · intro j r i h u
    rw [z.eq r h] at u
    exact g.pure _ (z.tr r) _ (z.mem h) u
  intro i h j r e
  obtain ⟨a₁,t₀⟩ := g.same _ (z.tr h) _ (z.tr r) e
  exact ⟨a₁,fun k u => by rw [z.eq h u,z.eq r u,t₀ _ (z.mem u)]⟩

namespace RawAdds
variable (g : RawAdds b D c D')
include g

theorem cols_le : cols b ⊆ cols c := fun _ e => col.mpr
  ⟨g.sub (col.mp e).1,g.cut.symm ▸ (col.mp e).2⟩

theorem prior (l : Reached b D i) : Reached c D' i := by
  induction l with
  | source v r => exact .source (g.sub v) (g.cut.symm ▸ r)
  | step x v t₀ ih => exact .step ih (g.cols_le v) (by rw [g.values _ v _ x.member];exact t₀)

theorem trim (l : Legal b D) (z : Settled c D' mask) : Adds b D (keep c mask) D' := by
  have r : rows b ⊆ rows (keep c mask) := fun _ v => z.row_iff.mpr (g.prior (l.reached v))
  refine ⟨r,g.cut,fun _ v => g.low _ (z.mem v),g.extent_le,g.sources_le,g.firm.trim z,
    g.output,g.input,g.copies,fun i h j p₁ => g.fresh _ h _ (z.tr p₁),?_⟩
  intro j p₁ i p₂
  have y : j ∈ cols (keep c mask) := col.mpr ⟨r (Gate.sub _ p₁),(col.mp (g.cols_le p₁)).2⟩
  rw [z.eq y (r p₂),g.values _ p₁ _ p₂]
end RawAdds

end NR15.Gate
