import FastLDMI.Audit.Sites.Descriptor
import FastLDMI.Arms.TJ.Cull.Tables

/-!
Refine the pointwise tables in a thinning pass to direct reads on three
bit arrays. The full union, difference, filter and intersection in the
mathematical description do not occur in either procedure. The charged
field operation in the active cell is a single division. `Pay.table`
already performs the scan and writes of these pointwise results.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ.Cull
variable {I : Type} [LinearOrder I] {A J U : Finset I}
    {a j u : I → Bool} {ψ : I → I}

def liveBit (a j : I → Bool) (ψ : I → I) (i : I) : Bool :=
  if a i then decide (ψ i = i) else j i

theorem liveBit_true (ha : ∀ i, a i = true ↔ i ∈ A) (hj : ∀ i, j i = true ↔ i ∈ J)
    (ψ : I → I) (i : I) :
    liveBit a j ψ i = true ↔ i ∈ live A J ψ := by
  by_cases e : i ∈ A <;> simp [liveBit,ha,hj,live,Dag.roots,e]

def idleCell (a j : I → Bool) (ψ : I → I) (u : I → Bool) (i : I) : Measured (Bool × K) :=
  ⟨(liveBit a j ψ i && u i,1),steps [
    .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
    .read,.jump,.read,.jump,.write,.write]⟩

def advanceCell (M : I → Symbol I K) (a j : I → Bool) (ψ : I → I) (u : I → Bool)
    (k : I) (z : Option I) (b : Bool) (i : I) : Measured (Bool × K) :=
  let ok := liveBit a j ψ i && (if i = k then b else u i)
  let q := if ψ i = k then coord M z i / coord M z k else 1
  ⟨(ok,q),steps [
    .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
    .read,.jump,.read,.jump,.write,.write,.read,.read,.jump,.read,
    .read,.jump,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.mul]⟩

theorem idleCell_exact (ha : ∀ i, a i = true ↔ i ∈ A) (hj : ∀ i, j i = true ↔ i ∈ J)
    (hu : ∀ i, u i = true ↔ i ∈ U) (ψ : I → I) :
    idleCell (K:=K) a j ψ u = Pay.idle A J ψ U := by
  funext i
  apply congrArg₂ Measured.mk _ rfl
  apply congrArg₂ Prod.mk _ rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,liveBit_true ha hj,hu,mem_inter]

theorem advanceCell_exact (ha : ∀ i, a i = true ↔ i ∈ A) (hj : ∀ i, j i = true ↔ i ∈ J)
    (hu : ∀ i, u i = true ↔ i ∈ U)
    (M : I → Symbol I K) (ψ : I → I) (k : I) (z : Option I) (b : Bool) :
    advanceCell M a j ψ u k z b = Pay.advance M A J ψ U k z b := by
  funext i
  apply congrArg₂ Measured.mk _ rfl
  apply congrArg₂ Prod.mk _ rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,liveBit_true ha hj,Pattern.remain,mem_filter]
  by_cases h : i = k <;> simp only [h,ite_true,ite_false,hu]

end FastLDMI.Audit.Sites
