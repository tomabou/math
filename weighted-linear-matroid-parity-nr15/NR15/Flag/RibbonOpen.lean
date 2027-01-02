import NR15.Flag.RibbonMeasure
import NR15.Flag.PaleFromBottom
/-! Top-down semantics of the physical contact table for a
slot. The quantification over depth is logical only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]

structure Under (x : Cabinet F) (g : ℕ) (i : Fin N)
    (s : Fin N → ℤ) (d : Ledger F N L) (X : Fin d.n → Fin N → F) : Prop where
  loc : ∀ j l, X j l ≠ 0 → l ∈ Level.cell x g i
  tint : ∀ j, solid s (d.tint j) (X j)
  price : ∀ j, Shadow.Below (wageOn N x g) (d.price j) (X j) (d.column j)

namespace Pale

variable {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}

def Passes (x : Cabinet F) (A : Matrix (Fin N) (Fin N) F)
    (τ : Reprice.Task K N) (f : L → K) (pay : L → ℤ)
    (s : Fin N → ℤ) (Y : Publication F N L) (B : Wedge.Form F V)
    (E : ℕ → (Fin N → F) →ₗ[F] V) (g : ℕ) :=
  ∃ (U H : Type) (_ : Fintype U) (D : Skew.Family F (Fin N) U)
    (R : Hubs D H) (p : Fin N → ℤ) (h : Fin N → Pile F)
    (P : H → FamilyOut F (Fin N)) (T : Set H)
    (z : Layer R p s h P) (q : z.Tops → Tagged F (Fin N) L),
    Release x A τ f pay Y g T z q ∧
      E g = (E (g+1)).comp (Shadow.back z) ∧ Shadow.Remote B (E (g+1)) z.hubs

structure Walk (x : Cabinet F) (A : Matrix (Fin N) (Fin N) F)
    (τ : Reprice.Task K N) (f : L → K) (pay : L → ℤ)
    (s : Fin N → ℤ) (Y : Publication F N L) (B : Wedge.Form F V)
    (E : ℕ → (Fin N → F) →ₗ[F] V) : Prop where
  step : ∀ g, (∃ i : Fin N, g < Level.depth x i.val) → Passes x A τ f pay s Y B E g

variable {d₀ : Ledger F N L} {W : Fin d₀.n → V} {p₀ : ℤ}

def Edge (x : Cabinet F) (g a : ℕ) (i : Fin N) (d₀ : Ledger F N L) (p₀ : ℤ)
    (W : Fin d₀.n → V) (E : ℕ → (Fin N → F) →ₗ[F] V) :=
  ∀ j, ∃ l : Fin N → F, (∀ t, l t ≠ 0 → t ∈ Level.cell x a i) ∧
    Shadow.Loose i (wageOn N x g) (priceInside d₀ j p₀ (wageOn N x g i)) l (d₀.column j) ∧
    E g l = W j

theorem Under_edge {X : Fin d₀.n → Fin N → F}
    (v : Under x g i s d₀ X) :
    Edge x g g i d₀ (wageOn N x g i) (E g ∘ X) E := by
  intro j
  refine ⟨X j,v.loc _,?_,rfl⟩
  rw [priceInside,add_sub_cancel_right]
  exact (v.price _).relax _

theorem revalue {q₀ r₀ : Fin N → ℤ} {b₀ : ℤ} {x₀ x₁ : Fin N → F}
    (l : Shadow.Loose i q₀ b₀ x₀ x₁)
    (a : ∀ t, x₀ t ≠ 0 → q₀ t = r₀ t) :
    Shadow.Loose i r₀ b₀ x₀ x₁ := by
  refine ⟨fun t m => (a _ m).symm.le.trans (l.bound t m),?_⟩
  intro t v
  rw [l.exact t v]
  by_cases h : x₀ t = 0
  · simp [h]
  rw [a _ h]

end Pale
end NR15.Flag.Ordered

