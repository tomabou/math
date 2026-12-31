import Rank2.OnlineMatrix.Rate
import Rank2.Online.Composite
import Rank2.Online.Ordinal
import Rank2.StripBound

/-! Divide the long side into uniform strips. The fixed indexing uses
one Euclidean quotient and remainder, including the padding case. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open MM Numbered
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    [Numbered I] {n k u w H : ℕ}

def strip (h : size I ≤ k*n) : I ↪ (Fin k × Fin n) :=
  (code.toEmbedding.trans (Fin.castLEEmb h)).trans finProdFinEquiv.symm.toEmbedding

def sectionAt (I : Type) [Numbered I] (i : Fin k × Fin n) : Option I :=
  let j := finProdFinEquiv i
  if h : j.val < size I then some (code.symm ⟨j.val,h⟩) else none

omit [Fintype I] in
theorem strip_val (h : size I ≤ k*n) (i : I) :
    (finProdFinEquiv (strip h i)).val = (code i).val := by
  change (finProdFinEquiv (finProdFinEquiv.symm (Fin.castLE h (code i)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

omit [Fintype I] in
theorem strip_at (h : size I ≤ k*n) (i : I) :
    sectionAt I (strip h i) = some i := by
  simp only [sectionAt,strip_val,dite_eq_left (code i).isLt,Fin.eta,Equiv.symm_apply_apply]

omit [Fintype I] in
theorem section_some (h : size I ≤ k*n) {i : Fin k × Fin n} {j : I}
    (he : sectionAt I i = some j) : strip h j = i := by
  simp only [sectionAt] at he
  split at he
  next hj =>
    cases Option.some.inj he
    apply finProdFinEquiv.injective
    apply Fin.ext
    rw [strip_val,Equiv.apply_symm_apply]
  contradiction

def padFirst (I J S : Type) [Fintype I] [Fintype S] [Numbered I] (k n : ℕ) :
    Code (Args I J S) (Mat (Fin k × Fin n) S) :=
  Code.matrix fun i j =>
    if h : (finProdFinEquiv i).val < size I then
      Code.get .fst (code.symm ⟨(finProdFinEquiv i).val,h⟩) j
    else .lit false

noncomputable def tall (p : Product (Fin n) J S) (h : size I ≤ k*n) : Product I J S :=
  ((Code.pair (padFirst I J S k n) (Code.matrix (fun i j => Code.get .snd i j))).seq
    (pieces p k)).seq (Code.getRows (strip h) id)

omit [Fintype I] [Numbered I] in
theorem slot_refl {A : Type*} (f : I → A) (z : A) (i : I) :
    slot (Function.Embedding.refl I) f z i = f i :=
  slot_up (Function.Embedding.refl I) f z i

omit [Fintype J] in
theorem pad_eq (h : size I ≤ k*n) :
    (padFirst I J S k n : Code (Args I J S) _) =
      padCode (strip h) (Function.Embedding.refl S) .fst := by
  unfold padFirst padCode Code.matrix
  congr 1
  funext i
  congr 1
  funext j
  dsimp only
  by_cases hi : i ∈ Set.range (strip h)
  · obtain ⟨a,rfl⟩ := hi
    simp only [slot_up,slot_refl,strip_val,dite_eq_left (code a).isLt,Fin.eta,Equiv.symm_apply_apply]
  · rw [slot_out _ _ _ hi,dite_eq_right]
    intro hj
    exact hi ⟨code.symm ⟨(finProdFinEquiv i).val,hj⟩,
      section_some h (by simp only [sectionAt,dite_eq_left hj])⟩

theorem tall_eq (p : Product (Fin n) J S) (h : size I ≤ k*n) :
    tall p h = padProduct (strip h) (Function.Embedding.refl J)
      (Function.Embedding.refl S) (pieces p k) := by
  have hs : (Code.matrix (fun i j => Code.get .snd i j) :
      Code (Args I J S) (Mat S J)) =
       padCode (Function.Embedding.refl S) (Function.Embedding.refl J) .snd := by
    simp only [padCode,slot_refl]
  rw [tall,padProduct,pad_eq h,hs]
  rfl

end Rank2.Online.Ordinal

