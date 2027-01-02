import NR15.Flag.BrineKnown
import NR15.Flag.PulseSafe
/-! Receipt for a numerically constructed pale interval with
the surviving token tree and the one-stage Bellman event. -/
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



variable (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)

open Aux Bundle
variable {B₀ : Wedge.Form F (Fin N → F)} {E₀ : Pullback F N}
    {W : Fin N → Fin N → F} {C : Fin d₀.n → Fin N → F}
    {D₀ : Brine.Request F} {P₀ Q₁ : Mix.Reg F N}
    (ticket : D₀.1.1 = (Slip.clear M,a.val,I))
    (plan : Layout r.sound a I)
    (pass : Pale.Walk x A τ f pay s y B₀ E₀)
    (v : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ C)
    (ws : Physical x s (Fold.bot a) (Fold.hub r.sound a) W)
    (sheet : Mix.Covers B₀.val P₀ Q₁ D₀.2.2.1)
    (read : ∀ i ∈ Fold.Body r.sound a \ Fold.Core r.sound a,
      P₀ false (D₀.2.1 i.val) (E₀ (Fold.gate r.sound a i) (axis F i)))
    (src₀ : Stores d₀ D₀.1.2.1.1)
    (columns : ∀ i, d₀.tint i = 1 → Q₁ true (Bundle.name D₀.1.2.1.1 i.val) (E₀ (Fold.bot a) (C i)))
    (tip : s (Fold.hub r.sound a) = 1 → Q₁ true (D₀.2.1 (Fold.hub r.sound a).val)
      (E₀ (Fold.bot a) (W (Fold.hub r.sound a))))
    (prices : ∀ i : Fin d₀.n, D₀.2.2.2 (Bundle.name D₀.1.2.1.1 i.val) =
      probe x (Fold.top a) (Fold.bot a) (Fold.hub r.sound a) (C i))
local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub (Profile.sound r) a)
local notation "adjust₀" => (Flood.oldArm (Profile.sound r) a W d₀ C)
local notation "base₀" => (Brine.input D₀)

local notation "X₁" => (Brine.job D₀)
local notation "V₁" => (Slip.draft X₁)
local notation "new₀" => (Batch.run V₁)
variable {K₀ : ℕ}
    (old : Bundle.Resides d₀ D₀.1.2.1.1 Fin.val D₀.1.2.2.2.2 D₀.1.2.2.2.1 K₀)
    (cell : AtCell x y s (Fold.bot a) (Fold.hub r.sound a) d₀)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    (pin : ∀ i : Fin d₀.n, Bundle.name D₀.1.2.1.1 i.val < D₀.1.2.1.2)
    (leaf : ∀ i < m, TagTree.Valid D₀.1.2.2.2.2 D₀.1.2.2.2.1 i {i} 2)

include r ticket plan calendar grows pass sheet read old columns tip prices ws v
  cell white binary pin leaf

theorem white_arrived :
    ∃ (D : Ledger F N (Fin m)) (src : ℕ → Fin m)
      (shape : Batch.Shape d₀ D V₁ src),
      Roll M x A τ f pay s y hub₀ bot₀ d₀ top₀ D ∧
      Under x top₀ hub₀ s D (Flood.fore r.sound a W C shape) ∧
      Filled M r.sound a I V₁ src ∧
      Bundle.Resides D new₀.1.1 Fin.val new₀.1.2 (Batch.base V₁+Batch.width V₁) (K₀+4) := by
  have u := input_knows r calendar grows ticket plan pass v ws sheet read old.toStores
    columns tip prices
  obtain ⟨D,src,h,z,p,a₀,n⟩ := Slip.flood_accept (X:=X₁) r old.toStores pin
    ticket plan cell white binary calendar grows ws v pass u
  refine ⟨D,src,h,z,p,a₀,?_⟩
  exact Batch.resides (x:=V₁) (src:=src) old h (fun i _ => leaf _ (src i).isLt) n

end Pale
end NR15.Flag.Ordered
