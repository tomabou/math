import GMP.Tour.Indexing

/-!
# Inverse positions of a sorted permutation
-/

namespace GMP.Tour.Order

open GMP.Cost GMP.Reduction.ArrayCode

def scatter (ids : Array ℕ) (i : ℕ) (a : Array ℕ) :=
  Cost.bind (Cost.read ids i 0) fun j => Cost.write a j i

def invert (ids : Array ℕ) (n : ℕ) :=
  Cost.bind (alloc n 0) (loop n (scatter ids))

theorem checkedInvert {E F : Type} [Field F] [DecidableEq F]
    {ids : E → Array ℕ} {n : E → ℕ} (hi : View F ids) (hn : View F n) :
    Checked F (fun z => keep z (invert (ids z) (n z))) := by
  have body : Checked F (fun z : ℕ × E × Array ℕ => keep z.2.1
      (scatter (ids z.2.1) z.1 z.2.2)) := by
    unfold scatter
    apply letKeep
    · exact .read .index (.comp (.fst (.snd .arg)) hi) (.fst .arg) (.lit .index 0)
    exact .update .index (.comp .fst .snd) (.snd .arg) (.fst (.fst .arg))
  have work := checkedLoop (body := fun i e => scatter (ids e) i) hn body
  exact .pipe (.extend .index hn (.lit .index 0)) work

structure Inverse (n : ℕ) (ids rev : Array ℕ) : Prop where
  size : rev.size = n
  left : ∀ i < n, load rev (load ids i) = i
  bound : ∀ j < n, load rev j < n
  right : ∀ j < n, load ids (load rev j) = j

theorem invert_spec {key : Digit} {n : ℕ} {ids : Array ℕ} (o : Indexing key n ids) :
    let z := invert ids n
    Inverse n ids z.1 ∧ z.2 ≤ 3+8*n := by
  let P := fun t (a : Array ℕ) => a.size = n ∧ ∀ j < t, load a (load ids j) = j
  have init : P 0 (Array.replicate n 0) := ⟨Array.size_replicate,by simp⟩
  have step (i) (hi : i < n) a (ok : P i a) :
      P (i+1) (scatter ids i a).1 ∧ (scatter ids i a).2 ≤ 3 := by
    change P (i+1) (a.setIfInBounds (load ids i) i) ∧ 3 ≤ 3
    refine ⟨⟨Array.size_setIfInBounds.trans ok.1,?_⟩,le_rfl⟩
    intro j hj
    by_cases eq : i = j
    · subst j
      simp [load,ok.1,show ids[i]?.getD 0 < n from o.bound hi]
    have ne : load ids i ≠ load ids j := mt (o.inj hi (show j < n by omega)) eq
    unfold load at ne ⊢
    rw [Array.getElem?_setIfInBounds,ite_eq_right ne]
    exact ok.2 _ (by omega)
  obtain ⟨ok,c⟩ := loop_bound _ init step
  refine ⟨⟨ok.1,ok.2,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := o.onto hj
    exact (ok.2 _ hi).trans_lt hi
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := o.onto hj
    exact congrArg (load ids) (ok.2 _ hi)
  simp only [invert,Cost.bind,alloc]
  omega

end GMP.Tour.Order
