import NR15.Flag.RibbonPull
/-! The currency of an inherited arm decreases by exactly
the increase of the pivot. -/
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
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]


namespace Pale
open TF
variable {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    {d₀ : Ledger F N L} {W : Fin d₀.n → V} {p₀ : ℤ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))

open Fold.Wave
variable {t : ℕ}



variable {X X₀ : Fin N → F} {r b : ℤ}


variable (a₀ : Travel x s E g t j j) (v : ∀ i, X i ≠ 0 → Travel x s E g t j i)



variable (low : Shadow.Below (wageOn N x t) b X X₀)
    (free : X₀ j = 0)
    (color : solid s r X)
include v low color

theorem debit_range (h : debit x g t j b X ≠ 0) :
    wageOn N x t j ≤ b ∧ b ≤ cap x g t j := by
  rw [debit] at h
  split at h
  next m => exact ⟨(paid v low color h).1,m⟩
  exact (h rfl).elim

theorem carry_color : solid s r (carry x g t j b X) := by
  intro i y
  by_cases d : i = j
  · subst i
    rw [carry_at] at y
    split at y
    · exact (y rfl).elim
    exact (paid v low color y).2
  rw [carry_off d] at y
  exact color _ y

omit color in
include free in
theorem covered : Shadow.Below (wageOn N x g)
    (b + wageOn N x t j - wageOn N x g j) (carry x g t j b X) X₀ := by
  constructor
  · intro i y
    by_cases d : i = j
    · subst i
      rw [carry_at] at y
      split at y
      · exact (y rfl).elim
      next h => unfold cap at h; omega
    rw [carry_off d] at y
    have := (v i y).rate d
    have := low.bound i y
    omega
  intro i
  by_cases d : i = j
  · subst i
    rw [free,carry_at]; unfold cap
    split_ifs <;> first | rfl | omega
  rw [low.exact,carry_off d]
  by_cases e : X i = 0
  · simp [e]
  have := (v i e).rate d
  split_ifs <;> first | rfl | omega

end Pale
end NR15.Flag.Ordered

