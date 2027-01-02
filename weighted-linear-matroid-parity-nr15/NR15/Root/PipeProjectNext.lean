import NR15.Root.PipePost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
open Hall
variable {U W L : Finset ℕ} {X : Columns F} {u₀ : ℕ → ℕ}
variable {A₁ B₁ : Columns F}
variable (w : Slice R V A a b U W B c d H r)
    (p : Best R (Pair V A a b) P)
    (t : Tilt.Turn R V A C P E (fun _ => 0))

    (m₀ : Post H V r P C S T A₁ B₁ X Y)
    (v₀ : Routed P V E r u₀ C)
include w p t m₀ v₀

theorem Slice.project_next (t₀ : plus r L = D) (s : L ⊆ S) (n : i ∈ D)
    (m : ∀ k ∈ L, Project V C a b P k (X k)) :
    Project W (turn B C E) c d (plus r P) i (Y i) := by
  rw [← t₀] at n
  rcases mem_plus.mp n with h|⟨k,h,rfl⟩
  · have f := m₀.rows (s h)
    have g := m₀.copy _ (s h)
    by_cases e : r i = i
    · simpa only [e] using w.expanded p t v₀ f (m _ h) g
    exact w.blank p t v₀ f e g.free (m₀.empty _ (s h) e)
  exact w.expanded p t v₀ (m₀.rows (s h)) (m _ h) (m₀.copy _ (s h))

open Gate NR15.Root.Port

omit w p t m₀ v₀ in
theorem exists_settled (b : Gate.Board) (D : Factors F) : ∃ m, Gate.Settled b D m := by
  classical
  exact ⟨fun i => decide (Gate.Reached b D i),fun _ => decide_eq_true_iff⟩

structure Change (g g₀ : Gate.Board) (D₁ : Factors F) (E S T : Finset ℕ) (r : ℕ → ℕ) : Prop
    where
  rows : Gate.rows g₀ = plus r S
  cols : Gate.cols g₀ = plus r T
  cut : sources g₀ = sources g
  output : ∀ i ∈ Gate.rows g₀, hue g₀ i = hue g i
  input : ∀ i ∈ Gate.cols g₀, i ∉ E → ink g₀ i = ink g i
  copies : ∀ i ∈ Gate.cols g₀, ∀ j ∈ Gate.cols g₀,
    family g₀ i = family g₀ j ↔ family g i = family g j
  consistent : ∀ i ∈ Gate.cols g₀, ∀ j ∈ Gate.cols g₀, family g₀ i = family g₀ j →
    ink g₀ i = ink g₀ j ∧ (i ∈ E ↔ j ∈ E)
  monochrome : ∀ j ∈ Gate.cols g₀, ∀ i ∈ Gate.rows g₀, Gate.axis g₀ D₁ j i ≠ 0 →
    hue g₀ i ≠ ink g₀ j
  same : ∀ i ∈ Gate.cols g₀, ∀ j ∈ Gate.cols g₀, family g₀ i = family g₀ j →
    ∀ k ∈ Gate.rows g₀, Gate.axis g₀ D₁ i k = Gate.axis g₀ D₁ j k

end NR15.Root.Pipe
