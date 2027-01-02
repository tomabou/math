import NR15.Flag.FloodFlags
import NR15.Flag.RibbonAccept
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))


namespace Slip


open Bundle NR15.Flag.Numerical

variable {X : ArrayIn F}
  (st : Bundle.Stores d₀ X.2.1.1)
  (base : ∀ i : Fin d₀.n, Bundle.name X.2.1.1 i.val < X.2.1.2)
  {l : Fin d₀.n} (dark : d₀.tint l = 1)
  {j₀ k₀ : ℕ}


variable {V₀ : Type} [AddCommGroup V₀] [Module F V₀]
    {E : ℕ → (Fin N → F) →ₗ[F] V₀}
    {B : Wedge.Form F V₀}
    {W : Fin d₀.n → V₀}


variable (ticket : X.1 = (clear M,a.val,I))
    (a₀ : Layout r.sound a I)
    (h₀ : AtCell x y s (Fold.bot a) (Fold.hub r.sound a) d₀)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    (calendar : Begins x A τ f pay s y 0)
    (grows : Growing N x 0)

variable {Y₁ : Fin N → Fin N → F}
    (base₀ : Physical x s (Fold.bot a) (Fold.hub r.sound a) Y₁)
    {U₀ : Fin d₀.n → Fin N → F}
    (under : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ U₀)
    (walk : Walk x A τ f pay s y B E)
    (known : Knows B E d₀ (E (Fold.top a) ∘ Flood.oldArm r.sound a Y₁ d₀ U₀) X)

include r ticket a₀ st h₀ white base₀ base binary grows calendar under walk known
theorem flood_accept :
    ∃ (D : Ledger F N (Fin m)) (src : ℕ → Fin m)
      (shape : Batch.Shape d₀ D (draft X) src),
      Roll M x A τ f pay s y (Fold.hub r.sound a) (Fold.bot a) d₀ (Fold.top a) D ∧
      Under x (Fold.top a) (Fold.hub r.sound a) s D (Flood.fore r.sound a Y₁ U₀ shape) ∧
      Filled M r.sound a I (draft X) src ∧
      ∀ i < Batch.pairs (draft X), (Batch.row (draft X) i).2.1.2.2 = (src i).val := by
  have y := present r calendar grows (Fold.wide le_rfl (Fold.depth r.sound a))
    (Fold.in_body.mp (Fold.home r.sound _))
  let b : Fin m := ⟨_,y⟩
  let e := fun j => Fold.Panel.serial M (I.2 j)
  let src := fun j => if w : e j < m then (⟨_,w⟩ : Fin m) else b
  have c : Filled M r.sound a I (draft X) src := draft_filled r ticket a₀
    (fun j w => by rw [show src j = ⟨_,w⟩ from dite_eq_left w])
  have g := sent r st base known ticket a₀
  have t := Flood.projected r.sound.own r.sums walk base₀ under h₀
  rw [← c.base] at t
  obtain ⟨D,p,w⟩ := realizeBatch r a₀ c h₀ st white binary g walk t
  exact ⟨D,src,w,p,Flood.remains r.sound.own r.sums walk base₀ under h₀ w
    c.base c.finish (p.check h₀),c,entries r a₀ c calendar grows⟩

end Slip
end Pale
end NR15.Flag.Ordered

