import NR15.Flag.PaleReread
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


include dup same seen begun latest indices
theorem shape_of
    (end₀ : Cloned σ d₁ d₁') (ag : Agreed Fin.val Fin.val d₁ d₁')
    (cash₀ : ∀ (i : Fin d.n) (j : Fin d'.n), i.val = j.val →
      d'.tint j = d.tint i ∧ d'.price j = d.price i)
    (cash₁ : ∀ (i : Fin d₁.n) (j : Fin d₁'.n), i.val = j.val →
      d₁'.tint j = d₁.tint i ∧ d₁'.price j = d₁.price i)
    (shape : Batch.Shape d d₁ b src) :
    Batch.Shape d' d₁' c src' := by
  refine ⟨by rw [← end₀.width,shape.size,dup.width_eq,same.width],?_,?_⟩
  · intro j e
    let i : Fin d₁.n := ⟨_,j.isLt.trans_eq end₀.width.symm⟩
    have l := e.trans_eq dup.width_eq
    obtain ⟨x,y,g,h⟩ := shape.left i l
    obtain ⟨w,p⟩ := cash₁ i j rfl
    have z : 0+i.val < Batch.width b := by rw [Nat.zero_add];exact l
    refine ⟨?_,?_,w.trans g,?_⟩
    · exact (end₀.atIdx i j rfl).trans
        ((congrArg (send F σ) x).trans (column_eq dup indices z).symm)
    · apply Finset.image_injective Fin.val_injective
      rw [ag i j rfl,y]
      exact (marks_eq dup same seen begun latest z).symm
    rw [p,h,dup.rates_eq,dup.exit_eq]
  intro j l e
  let i : Fin d₁.n := ⟨_,j.isLt.trans_eq end₀.width.symm⟩
  let k : Fin d.n := ⟨_,l.isLt.trans_eq same.width.symm⟩
  rw [dup.width_eq] at e
  obtain ⟨x,y,g,h⟩ := shape.right i k e
  obtain ⟨w,p⟩ := cash₁ i j rfl
  obtain ⟨u,t⟩ := cash₀ k l rfl
  refine ⟨?_,?_,w.trans (g.trans u.symm),?_⟩
  · rw [end₀.atIdx i j rfl,x,same.atIdx k l rfl]
  · apply Finset.image_injective Fin.val_injective
    rw [ag i j rfl,y,seen k l rfl]
  rw [p,h,t,dup.seat_eq,dup.exit_eq]

end Ivory
end NR15.Flag.Aux
