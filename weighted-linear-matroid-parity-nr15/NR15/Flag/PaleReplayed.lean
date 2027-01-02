import NR15.Flag.PalePrior
import NR15.Flag.PaleMatch
import NR15.Flag.PaleFair
import NR15.Flag.PaleSatellite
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
  {X X' : Brine.Request F}
  (bill : X.1.1 = (Slip.clear P₀,a.val,I))
  (bill' : X'.1.1 = (Slip.clear P₁,a'.val,Mix.applyIds w.1 I))
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "H₀" => (Fold.hub p₀ a)
local notation "H₁" => (Fold.hub p₁ a')
local notation "sat₀" => (Fold.Body p₀ a \ Fold.Core p₀ a)
local notation "sat₁" => (Fold.Body p₁ a' \ Fold.Core p₁ a')
namespace Ivory
open Ordered.Pale.Slip NR15.Run Numerical

variable {l : ℕ}

local notation "V₀" => (draft (Brine.job X))
local notation "V₁" => (draft (Brine.job X'))
local notation "I₁" => (Mix.applyIds (Prod.fst w) I)
variable {k o : ℕ} {src : ℕ → Fin m}
    {D₀ : Ledger F N (Fin m)}
    {B : TagTree.Array}
    (post : Bundle.Resides D₀ (Batch.run (draft (Brine.job X))).1.1 Fin.val B k o)
    (old : AtCell x Y s (Fold.bot a) (Fold.hub r.sound a) d)
    (base : AtCell y Y' s' (Fold.bot a') (Fold.hub r'.sound a') d')
    (same : Cloned σ d d')
    (cal : Begins y A' τ' f' pay' s' Y' 0) (g₁ : Growing M y 0)
    (flow : Roll P₀ x A τ f pay s Y (Fold.hub r.sound a)
       (Fold.bot a) d (Fold.top a) D₀)
    (shape : Batch.Shape d D₀ (draft (Brine.job X)) src)
    (fill : Filled P₀ r.sound a I (draft (Brine.job X)) src)
    (shade : ∀ i, Aux.survives x w i → s' (σ i) = s i) (dye : Paint y s')
    (copiedRows : X'.2.2.1 = Brine.recover (Brine.pass X,X'.2.1,w.1))
    (handle : X'.1.2.1 = X.1.2.1)
    (limit : X'.1.2.2.2.1 = X.1.2.2.2.1)
    (safe : ∀ i < Bundle.count X'.1.2.1.1,
      Bundle.name X'.1.2.1.1 i ≠ (Brine.pass X').1.2.2)
    (inj : Function.Injective (fun i : Fin M => X'.2.1 i.val))
include r r' g₀ a₀ t legs calendar L bill bill' copiedRows handle limit safe inj

theorem duplicated : Batch.Duplicate w.1 V₀ V₁ := by
  have p := congrArg Prod.fst handle
  have s : ∀ i < Bundle.count X.1.2.1.1,
      Bundle.name X.1.2.1.1 i ≠ (Brine.pass X').1.2.2 := by
    rw [← handle];exact safe
  have z := replay_contacts r r' g₀ a₀ t bill bill' copiedRows p s inj
  exact (imitated (X:=Brine.job X) (X':=Brine.job X') r r' g₀ a₀ t legs calendar L
    bill bill' z handle limit).duplicate

include cal g₁ post old base same flow shape fill shade dye
theorem replayed {l : ℕ}
    (eq : X'.1.2.2.2.2 = B)
    (current : Bundle.Resides d' X'.1.2.1.1 Fin.val B X'.1.2.2.2.1 l)
    (leaves : ∀ i < m', TagTree.Valid B X'.1.2.2.2.1 i {i} 2) :
    Batch.Duplicate w.1 V₀ V₁ ∧
    ∃ (D₁ : Ledger F M (Fin m')) (src' : ℕ → Fin m'),
      Roll P₁ y A' τ' f' pay' s' Y' H₁ (Fold.bot a') d' (Fold.top a') D₁ ∧
      Cloned σ D₀ D₁ ∧ Batch.Shape d' D₁ V₁ src' ∧ Filled P₁ p₁ a' I₁ V₁ src' ∧
      Bundle.Resides D₁ (Batch.run V₁).1.1 Fin.val (Batch.run V₁).1.2
        (Batch.base V₁+Batch.width V₁) (l+4) := by
  have dup := duplicated r r' g₀ a₀ t legs calendar L bill bill' copiedRows handle limit safe inj
  have old₀ := current
  rw [handle] at old₀
  have seen := prior_marks post old₀ shape
  obtain ⟨D₁,t,u,m,b,f,n⟩ := recreated r r' g₀ a₀ t legs calendar L (X':=Brine.job X') bill'
    fill cal g₁ old base same seen dup flow shape shade dye
  have s : Batch.old V₁ = B := eq
  refine ⟨dup,D₁,t,u,m,b,f,Batch.resides (x:=V₁) (src:=t) ?_ b ?_ n⟩
  · rw [s];exact current
  intro i _
  rw [s];exact leaves _ (t i).isLt

end Ivory
end NR15.Flag.Aux
