import NR15.Flag.RibbonCarry
/-! New arms can be exact at the attachment endpoint. The old
arms need only their pivot correction. -/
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


local notation "top₀" => Fold.top a
local notation "bot₀" => Fold.bot a
local notation "hub₀" => Fold.hub b₀ a
local notation "slide₀" => slide x b₀ a d₀ X



variable {d : Ledger F N L} {b : Batch.Input F} {src : ℕ → L}
    (h₀ : Batch.Shape d₀ d b src)

def displayed (x : Cabinet F) (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (X : Fin d₀.n → Fin N → F) (h₀ : Batch.Shape d₀ d b src)
    (i : Fin d.n) : Fin N → F :=
  if m : i.val < Batch.width b then d.column i else
    let q := Bundle.Fringe.Shape.size h₀
    slide x b₀ a d₀ X ⟨i.val - Batch.width b,by omega⟩

theorem displayed_left (i : Fin d.n) (m : i.val < Batch.width b) :
    displayed x b₀ a X h₀ i = d.column i := by
  rw [displayed,dite_eq_left m]

theorem displayed_right (i : Fin d.n) (j : Fin d₀.n) (m : i.val = Batch.width b + j.val) :
    displayed x b₀ a X h₀ i = slide₀ j := by
  rw [displayed,dite_eq_right (show ¬i.val < Batch.width b by omega)]
  exact congrArg (slide x b₀ a d₀ X) (Fin.ext (by dsimp; omega))

include o sum w v orig in
theorem displayed_under (l : Batch.seat b = wageOn N x bot₀ hub₀)
    (r : Batch.exitPrice b = wageOn N x top₀ hub₀)
    (h : AtCell x Y s top₀ hub₀ d) :
    Under x top₀ hub₀ s d (displayed x b₀ a X h₀) := by
  constructor
  · intro i q e
    rcases Bundle.Fringe.Shape.locate h₀ i with m|⟨j,m⟩
    · rw [displayed_left h₀ _ m] at e
      exact h.zone _ _ e
    rw [displayed_right h₀ _ _ m] at e
    exact Fold.persists (Fold.in_core.mpr (at_core v j _ e)) le_rfl (Fold.depth b₀ a)
  · intro i
    rcases Bundle.Fringe.Shape.locate h₀ i with m|⟨j,m⟩
    · rw [displayed_left h₀ _ m]
      exact h.valid.hues i
    rw [displayed_right h₀ _ _ m,(Bundle.Fringe.Shape.right h₀ _ _ m).2.2.1]
    exact slide_color o sum w v j
  intro i
  rcases Bundle.Fringe.Shape.locate h₀ i with m|⟨j,m⟩
  · rw [displayed_left h₀ _ m]
    exact Shadow.Below.same (h.valid.prices i)
  rw [displayed_right h₀ _ _ m,(Bundle.Fringe.Shape.right h₀ _ _ m).1,(Bundle.Fringe.Shape.right h₀ _ _ m).2.2.2,l,r]
  exact slide_price o sum w v orig _

end Pale
end NR15.Flag.Ordered

