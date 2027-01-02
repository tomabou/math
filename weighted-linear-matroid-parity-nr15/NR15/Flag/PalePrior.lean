import NR15.Flag.PaleRecreated
import NR15.Flag.PaleDuplicate
import NR15.Flag.PaleTwins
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


open NR15.Tier NR53.Packing NR15.Run Ordered.Pale
variable [DecidableEq F] {d : Ledger F N (Fin m)} {d' : Ledger F M (Fin m')}
  {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
  {w : Log} {hit : Set (Fin N)}

  {d₁ : Ledger F N (Fin m)} {d₁' : Ledger F M (Fin m')}
  {b c : Batch.Input F} {src : ℕ → Fin m} {src' : ℕ → Fin m'}
  {P : Mem ℕ} {u : ℕ}
  (dup : Batch.Duplicate P b c)
  (same : Cloned σ d d') (seen : Agreed Fin.val Fin.val d d')
  (begun : ∀ i < Batch.pairs b, (Batch.row b i).2.1.2.2 = (src i).val)
  (latest : ∀ i < Batch.pairs c, (Batch.row c i).2.1.2.2 = (src' i).val)
  (indices : ∀ i < Batch.pairs b, ∃ j k : Fin N,
    (Batch.row b i).2.1.1 = j.val ∧ (Batch.row b i).2.1.2.1 = k.val ∧
    P j.val = (σ j).val ∧ P k.val = (σ k).val)
namespace Ivory
open Ordered.Pale.Batch NR15.Run Numerical

open Bundle
theorem prior_marks {B : TagTree.Array} {k k' n n' : ℕ}
    (post : Resides d₁ (Batch.run b).1.1 Fin.val B n k)
    (current : Resides d' (Batch.handle b).1 Fin.val B n' k')
    (shape : Batch.Shape d d₁ b src) :
    Agreed Fin.val Fin.val d d' := by
  intro i j e
  obtain ⟨l,z⟩ := Fringe.Shape.exists_old shape i
  have r := post.trace l
  have c : i.val < Bundle.count (Batch.handle b).1 := by rw [current.len,e];exact j.isLt
  have t : Bundle.token (Batch.run b).1.1 (Batch.width b+i.val) =
      Bundle.token (Batch.handle b).1 i.val :=
    (Fringe.right (y:=Batch.install (Batch.bundle b)) c).2.2.2
  rw [z,t,e,(Fringe.Shape.right shape _ _ z).2.1] at r
  exact same_support (current.trace j) r

end Ivory
end NR15.Flag.Aux
