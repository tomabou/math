import NR15.Flag.PaleReshape
import NR15.Flag.PaleAtBase
import NR15.Flag.PaleIndexing
import NR15.Flag.PaleCarried
import NR15.Flag.PaleParcel
import NR15.Flag.PaleTriplet
import NR15.Flag.PaleRecover
import NR15.Flag.WarmLegs
import NR15.Flag.WarmWage
import NR15.Flag.PublicDyad
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}


open NR15.Tier NR53.Packing Ordered.Pale
variable [DecidableEq F] {d : Ledger F N (Fin m)} {d' : Ledger F M (Fin m')}
  {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
  {w : Log} {hit : Set (Fin N)}
  {a : Fold.Slot x} {a' : Fold.Slot y}
  (r : Profile P₀ x τ f) (r' : Profile P₁ y τ' f')
  (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
  (t : Ridge.Lift r.sound r'.sound w σ a a')
  (legs : Legs x w σ P₀ P₁ code code')
  (calendar : Begins x A τ f pay s Y 0)
  {I : Ids} (L : Layout r.sound a I)
  {X X' : Slip.ArrayIn F}
  (bill : X.1 = (Slip.clear P₀,a.val,I))
  (bill' : X'.1 = (Slip.clear P₁,a'.val,Mix.applyIds w.1 I))
  (replay : ∀ i ∈ Fold.Body r.sound a \ Fold.Core r.sound a, X'.2.2.1 (σ i).val = X.2.2.1 i.val)
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "H₀" => (Fold.hub p₀ a)
local notation "H₁" => (Fold.hub p₁ a')
local notation "sat₀" => (Fold.Body p₀ a \ Fold.Core p₀ a)
local notation "sat₁" => (Fold.Body p₁ a' \ Fold.Core p₁ a')
namespace Ivory
open Ordered.Pale.Slip NR15.Run Numerical

variable {l : ℕ} {src : ℕ → Fin m} {src' : ℕ → Fin m'}
    {V₀ : Batch.Input F} (fill : Filled P₀ r.sound a I V₀ src)
    (cal : Begins y A' τ' f' pay' s' Y' 0) (g₁ : Growing M y 0)


variable {D₀ : Ledger F N (Fin m)} {D₁ : Ledger F M (Fin m')}
   (old : AtCell x Y s (Fold.bot a) (Fold.hub r.sound a) d)
   (base : AtCell y Y' s' (Fold.bot a') (Fold.hub r'.sound a') d')
   (same : Cloned σ d d') (seen : Agreed Fin.val Fin.val d d')
   (dup : Batch.Duplicate w.1 V₀ (Slip.draft X'))
   (flow : Roll P₀ x A τ f pay s Y (Fold.hub r.sound a)
       (Fold.bot a) d (Fold.top a) D₀)
   (shape : Batch.Shape d D₀ V₀ src)
   (shade : ∀ i, Aux.survives x w i → s' (σ i) = s i) (dye : Paint y s')
local notation "V₁" => (Slip.draft X')
local notation "I₁" => (Mix.applyIds (Prod.fst w) I)

include r r' L g₀ a₀ t cal g₁ bill' legs fill calendar old base same seen dup flow shape shade dye

theorem recreated :
    ∃ (D₁ : Ledger F M (Fin m')) (src' : ℕ → Fin m'),
      Roll P₁ y A' τ' f' pay' s' Y' H₁ (Fold.bot a') d' (Fold.top a') D₁ ∧
      Cloned σ D₀ D₁ ∧ Batch.Shape d' D₁ V₁ src' ∧ Filled P₁ p₁ a' I₁ V₁ src' ∧
      ∀ i < Batch.pairs V₁, (Batch.row V₁ i).2.1.2.2 = (src' i).val := by
  obtain ⟨D₁,z,h,c,g⟩ := carried legs r' g₀ a₀ t shade cal dye
    le_rfl (add_comm _ _) base same seen flow
  obtain ⟨src',w,v⟩ := filled_again r r' g₀ a₀ t L bill' cal g₁
  have u := entries r L fill calendar g₀
  have e := exits r r' g₀ a₀ t calendar L fill
  have b := shape_of dup same seen u v e c g (Cloned.at_below g₀ a₀ t shade old base same)
    (Cloned.at_top g₀ a₀ t shade (flow.check old) h c) shape
  exact ⟨D₁,src',z,c,b,w,v⟩

end Ivory
end NR15.Flag.Aux
