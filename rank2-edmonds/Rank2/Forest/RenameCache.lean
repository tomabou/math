import Rank2.Forest.Dues

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.Forest.Epoch.Rename
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K I J H : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {A B : Wire} {g : Gauge K}
    {Y : Memory m p} {E : Support m} {e : I → Line m}
    {x : A K} {z : Fin d → K} {a : Fin m → K} {v : Probe p K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {l : Spool s n K}


variable [Fintype I] [Fintype J]

theorem cols [DecidableEq H] (q : J ≃ I) (w : I → H) :
    Cup.cols w = Cup.cols (w ∘ q) := by
  ext x
  simp only [Cup.cols,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨q.symm i,by rw [Equiv.apply_symm_apply]⟩
  rintro ⟨i,rfl⟩
  exact ⟨q i,rfl⟩

theorem main (Y : Memory m p) (q : J ≃ I) (e : I → Line m) :
    Cup.main Y e = Cup.main Y (e ∘ q) :=
  congrArg (Meso.Cache.needs Y) (cols q e)

abbrev Pair (n : ℕ) (S : Finset (Line m)) :=
  Both (Mat (Fin n) ↥S) (Mat (Line m) ↥S)

abbrev Right (m : ℕ) (S : Finset (Fin p)) := Mat (Line m) ↥S

def cache {S T : Finset (Line m)} (h : S = T) (z : Code A (Pair n S)) :
    Code A (Pair n T) := h ▸ z

def right {S T : Finset (Fin p)} (h : S = T) (z : Code A (Right m S)) :
    Code A (Right m T) := h ▸ z

def pairView (S : Finset (Line m)) (L : Matrix (Fin n) (Line m) K) (C : Mid m K) :
    Pair n S K := (L.submatrix id Subtype.val,C.submatrix id Subtype.val)

def rightView (S : Finset (Fin p)) (R : EntryTable m p K) :
    Right m S K := R.submatrix id Subtype.val

theorem cache_ok {S T : Finset (Line m)} (he : S = T) {y : Code A (Pair n S)}
    (hy : Ref g y x (pairView S L C)) : Ref g (cache he y) x (pairView T L C) := by
  subst T
  exact hy

theorem right_ok {S T : Finset (Fin p)} (he : S = T) {y : Code A (Right m S)}
    (hy : Ref g y x (rightView S R)) : Ref g (right he y) x (rightView T R) := by
  subst T
  exact hy

end Rank2.Forest.Epoch.Rename

