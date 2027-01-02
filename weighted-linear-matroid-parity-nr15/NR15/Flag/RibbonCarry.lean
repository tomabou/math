import NR15.Flag.RibbonUnder
/-! Build the certificate needed by the compressed reader
before selecting any of the newly entering pairs. -/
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


variable {X : Fin d₀.n → Fin N → F}
    (w : Walk x A τ f pay s Y B E)
    (v : Under x (Fold.bot a) (Fold.hub b₀ a) s d₀ X)
    (orig : AtCell x Y s (Fold.bot a) (Fold.hub b₀ a) d₀)

def slide (x : Cabinet F) (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (d₀ : Ledger F N L) (X : Fin d₀.n → Fin N → F) (i : Fin d₀.n) :=
  carry x (Fold.top a) (Fold.bot a) (Fold.hub b₀ a) (d₀.price i) (X i)

local notation "top₀" => Fold.top a
local notation "bot₀" => Fold.bot a
local notation "hub₀" => Fold.hub b₀ a
local notation "slide₀" => slide x b₀ a d₀ X

include v in
theorem at_core (i : Fin d₀.n) (l) (u : slide₀ i l ≠ 0) :
    l ∈ Level.cell x bot₀ hub₀ := by
  by_cases h : l = hub₀
  · rw [h]; exact Fold.in_core.mp (Fold.bottom _ _)
  unfold slide at u
  rw [carry_off h] at u
  exact v.loc i l u

include v o sum w
theorem trajectory (i : Fin d₀.n) :
    ∀ l, X i l ≠ 0 → Travel x s E top₀ bot₀ hub₀ l :=
  fun l h => Travel.body o sum w (Fold.in_core.mpr (v.loc _ _ h))

theorem slide_color (i : Fin d₀.n) : solid s (d₀.tint i) (slide₀ i) :=
  carry_color (trajectory o sum w v i) (v.price i) (v.tint i)

theorem slide_pull (i : Fin d₀.n) :
    E top₀ (slide₀ i) = E bot₀ (X i) -
      debit x top₀ bot₀ hub₀ (d₀.price i) (X i) • E bot₀ (axis F hub₀) :=
  carry_pull (Travel.body o sum w (Fold.bottom b₀ a)) (trajectory o sum w v i)

include orig
theorem slide_price (i : Fin d₀.n) :
    Shadow.Below (wageOn N x top₀)
      (priceInside d₀ i (wageOn N x bot₀ hub₀) (wageOn N x top₀ hub₀))
      (slide₀ i) (d₀.column i) :=
  covered (trajectory o sum w v i) (v.price i) (orig.valid.pack.free (some i))

theorem ready :
    Edge x top₀ bot₀ hub₀ d₀ (wageOn N x bot₀ hub₀)
      (E top₀ ∘ slide₀) E :=
  fun i => ⟨slide₀ i,at_core v i,(slide_price o sum w v orig i).relax _,rfl⟩

end Pale
end NR15.Flag.Ordered

