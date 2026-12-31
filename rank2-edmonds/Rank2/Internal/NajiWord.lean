import Rank2.Internal.NajiParity
/-! Directed chord diagrams and words. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical

variable {V : Type} {E : V → V → Prop} {p m : V → ℕ} {w : V × Bool → ℕ} {i j : V}

structure Diagram (E : V → V → Prop) (p m : V → ℕ) : Prop where
  left : Function.Injective p
  right : Function.Injective m
  apart : ∀ i j, p i ≠ m j
  graph : ∀ i j, E i j ↔ i ≠ j ∧ chord (p i) (m i) (p j) (m j) = 1

def double (p m : V → ℕ) (a : V × Bool) := if a.2 then p a.1 else m a.1

theorem Diagram.inj (q : Diagram E p m) : Function.Injective (double p m) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩
  · simp [double,q.right.eq_iff]
  · simp [double,(q.apart j i).symm]
  · simp [double,q.apart i j]
  · simp [double,q.left.eq_iff]

theorem Diagram.linear (q : Diagram E p m) (h : ∀ i, p i < m i) :
    Word E (double p m) := by
  refine ⟨q.inj,h,?_⟩
  intro i j
  by_cases eq : i = j
  · subst j
    simp [q.graph,Between,double]
  rw [q.graph,chord,bit_ne,span_linear (h i) (q.apart j i),
    span_linear (h i) (q.right.ne (Ne.symm eq))]
  simp [Between,double,eq]

theorem Word.diagram (q : Word E w) :
    Diagram E (fun i => w (i,true)) (fun i => w (i,false)) := by
  have ne (i j) : w (i,true) ≠ w (j,false) :=
    fun h => by have := congrArg Prod.snd (q.inj h); simp at this
  refine ⟨fun _ _ h => congrArg Prod.fst (q.inj h),fun _ _ h => congrArg Prod.fst (q.inj h),
    ne,?_⟩
  intro i j
  rw [q.cross,chord,bit_ne]
  by_cases eq : i = j
  · subst j
    simp [Between]
  have hn : w (j,false) ≠ w (i,false) :=
    fun h => eq (congrArg Prod.fst (q.inj h).symm)
  simp [eq,Between,span_linear (q.order i) (ne j i),span_linear (q.order i) hn]

def swapAt (p m : V → ℕ) (h : V → Prop) (i : V) := if h i then m i else p i

theorem Diagram.swap (q : Diagram E p m) (h : V → Prop) :
    Diagram E (swapAt p m h) (swapAt m p h) := by
  constructor
  · intro i j e
    by_cases hi : h i <;> by_cases hj : h j <;>
      simp [swapAt,hi,hj,q.left.eq_iff,q.right.eq_iff,q.apart,(q.apart j i).symm] at e <;>
      exact e
  · intro i j e
    by_cases hi : h i <;> by_cases hj : h j <;>
      simp [swapAt,hi,hj,q.left.eq_iff,q.right.eq_iff,q.apart,(q.apart j i).symm] at e <;>
      exact e
  · intro i j e
    by_cases hi : h i <;> by_cases hj : h j <;>
      simp [swapAt,hi,hj,q.left.eq_iff,q.right.eq_iff,q.apart,(q.apart j i).symm] at e <;>
      subst j <;> contradiction
  · intro i j
    rw [q.graph]
    by_cases hi : h i <;> by_cases hj : h j <;>
      simp only [swapAt,hi,hj,ite_true,ite_false]
    · rw [chord_swap (m i),chord_rev _ _ (m j)]
    · rw [chord_swap (m i)]
    · rw [chord_rev _ _ (m j)]

theorem Diagram.word (q : Diagram E p m) : ∃ w, Word E w := by
  have h := q.swap (fun i => m i < p i)
  refine ⟨_,h.linear ?_⟩
  intro i
  have := q.apart i i
  unfold swapAt
  split <;> omega

def labels (p m : V → ℕ) (i j : V) : Bit := span (p i) (m i) (p j)

theorem Diagram.chord (q : Diagram E p m) (i j : V) (h : i ≠ j) :
    Naji.chord (p i) (m i) (p j) (m j) = test (E i j) := by
  by_cases e : E i j
  · rw [((q.graph i j).mp e).2, test_one.mpr e]
  · have ne : Naji.chord (p i) (m i) (p j) (m j) ≠ 1 := fun g => e ((q.graph i j).mpr ⟨h,g⟩)
    exact ((binary _).resolve_right ne).trans (test_zero.mpr e).symm

theorem Diagram.far (q : Diagram E p m) (n : i ≠ j) (h : ¬E i j) :
    span (p i) (m i) (m j) = labels p m i j := by
  have s := (q.chord i j n).trans (test_zero.mpr h)
  exact (sub_eq_zero.mp s).symm

theorem Diagram.close (q : Diagram E p m) (h : E i j) :
    span (p i) (m i) (m j) = labels p m i j - 1 := by
  have s := ((q.graph i j).mp h).2
  unfold Naji.chord at s
  unfold labels
  linear_combination (norm := abel) -s

end Rank2.Internal.Naji
