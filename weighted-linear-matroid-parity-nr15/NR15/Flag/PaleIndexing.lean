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


include r r' L g₀ a₀ t calendar fill in
theorem exits (l : ℕ) (e : l < Batch.pairs V₀) : ∃ i j : Fin N,
    (Batch.row V₀ l).2.1.1 = i.val ∧ (Batch.row V₀ l).2.1.2.1 = j.val ∧
    w.1 i.val = (σ i).val ∧ w.1 j.val = (σ j).val := by
  rw [fill.amount] at e
  obtain ⟨i,m,z⟩ := L.hit ⟨l,e⟩
  obtain ⟨j,n,q,_⟩ := pair_fringe r calendar g₀ m.1
  have h := (fill.data ⟨l,e⟩ i z).1
  change (Batch.row V₀ l).2.1 = _ at h
  refine ⟨i,j,by rw [h],by rw [h];exact q,?_,?_⟩
  · exact a₀.names i (t.survives p₀ p₁ g₀ a₀ (mem_sdiff.mp m.1).1)
  exact a₀.names j (t.survives p₀ p₁ g₀ a₀ (mem_sdiff.mp n).1)

include r r' L g₀ a₀ t cal g₁ bill' in
theorem filled_again :
    ∃ src' : ℕ → Fin m', Filled P₁ p₁ a' (Mix.applyIds w.1 I) (draft X') src' ∧
      ∀ i < Batch.pairs (draft X'), (Batch.row (draft X') i).2.1.2.2 = (src' i).val := by
  have z := present r' cal g₁ (Fold.wide le_rfl (Fold.depth p₁ a'))
    (Fold.in_body.mp (Fold.home p₁ _))
  let b : Fin m' := ⟨_,z⟩
  let e := fun j => Fold.Panel.serial P₁ ((Mix.applyIds w.1 I).2 j)
  let src := fun j => if h : e j < m' then (⟨_,h⟩ : Fin m') else b
  have b₁ := t.ordered_map p₀ p₁ g₀ a₀ L
  have c : Filled P₁ p₁ a' (Mix.applyIds w.1 I) (draft X') src := draft_filled r' bill' b₁
    (fun j h => by rw [show src j = ⟨_,h⟩ from dite_eq_left h])
  exact ⟨src,c,entries r' b₁ c cal g₁⟩

end Ivory
end NR15.Flag.Aux
