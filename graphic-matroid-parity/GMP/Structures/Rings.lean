import GMP.Structures.Auto
import Mathlib.Logic.Equiv.Basic

/-!
# Mutable circular lists by permutation transpositions

A header is just another slot. Empty lists and unused slots are fixed
points. Insertion after a location swaps that location's successor
with the new slot's successor. Deletion swaps with the predecessor.
The two arrays encode a permutation and its inverse.
-/

namespace GMP.Structures.Rings

open GMP.Cost

abbrev Data := Array ℕ × Array ℕ
abbrev Pair := ℕ × ℕ
abbrev Boot := (ℕ × Array ℕ) × Array ℕ

def setSelf (i : ℕ) (s : Boot) : Run Boot :=
  Cost.bind (edit ((s.1.1,i,s.2),s.1.2) i i) fun z =>
    edit ((z.1.1,z.2),z.1.2.2) z.1.2.1 z.1.2.1

def fill (z : Boot) : Run Data :=
  let v := loop z.1.1 setSelf z
  ((v.1.1.2,v.1.2),v.2)

def start (n : ℕ) : Run Data :=
  Cost.bind (extend n n 0) fun z =>
  Cost.bind (extend z z.1 0) fill

/-- Exchange the two outgoing links and correct their incoming links. -/
def splice (s : Pair × Data) : Run Data :=
  Cost.bind (read s.2.1 s.1.1 0) fun a =>
  Cost.bind (read s.2.1 s.1.2 0) fun b =>
  Cost.bind (edit ((s.1,a,b,s.2.2),s.2.1) s.1.1 b) fun u =>
  Cost.bind (edit u u.1.1.2 u.1.2.1) fun w =>
  Cost.bind (edit ((w.1.1.1,w.1.2.2.1,w.2),w.1.2.2.2) w.1.2.1 w.1.1.2) fun v =>
  edit (v.1.2.2,v.2) v.1.2.1 v.1.1

/-- Detach a single vertex. The slot becomes available for reuse. -/
def detach (s : ℕ × Data) : Run Data :=
  Cost.bind (read s.2.2 s.1 0) fun before =>
  splice ((before,s.1),s.2)

section
variable {F : Type} [Field F] [DecidableEq F]
theorem start_checked : Checked F start := by certify_cost
theorem splice_checked : Checked F splice := by certify_cost
theorem detach_checked : Checked F detach := by certify_cost
end

theorem start_cost (n : ℕ) : (start n).2 = 5+11*n := by
  have hc (k : ℕ) (s : Boot) : (loop k setSelf s).2 = 1+5*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [loop_succ]
      simp only [setSelf,Cost.bind_cost,Cost.edit,Cost.write] at *
      omega
  simp only [start,fill,Cost.bind,Cost.extend,Cost.alloc,hc]
  omega

theorem splice_cost (s : Pair × Data) : (splice s).2 = 11 := rfl
theorem detach_cost (s : ℕ × Data) : (detach s).2 = 13 := rfl

def atIndex (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def Maps (a : Array ℕ) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  a.size = n ∧ ∀ i, i < n → atIndex a i = f i

structure Valid (A : Data) (n : ℕ) (σ : Equiv.Perm ℕ) : Prop where
  left : Maps A.1 n σ
  right : Maps A.2 n σ.symm
  outside : ∀ i, n ≤ i → σ i = i

variable {A : Data} {n i j : ℕ} {σ : Equiv.Perm ℕ}

theorem Valid.bound (v : Valid A n σ) (h : i < n) : σ i < n := by
  apply Nat.lt_of_not_le
  intro e
  have hi := σ.injective (v.outside _ e)
  omega

theorem Valid.bound' (v : Valid A n σ) (h : i < n) : σ.symm i < n := by
  apply Nat.lt_of_not_le
  intro e
  have := v.outside _ e
  rw [Equiv.apply_symm_apply] at this
  omega

theorem set_index (a : Array ℕ) (i j x : ℕ) (hi : i < a.size) :
    atIndex (a.setIfInBounds i x) j = if j = i then x else atIndex a j := by
  simp only [atIndex,Array.getElem?_setIfInBounds,hi,ite_true]
  by_cases e : i = j
  · subst j; simp
  · simp [e,Ne.symm e]

theorem start_valid (n : ℕ) : Valid (start n).1 n (Equiv.refl ℕ) := by
  let s := ((n,Array.replicate n 0),Array.replicate n 0)
  have h (k : ℕ) (hk : k ≤ n) :
      let z := (loop k setSelf s).1
      z.1.2.size = n ∧ z.2.size = n ∧ ∀ i < k, atIndex z.1.2 i = i ∧ atIndex z.2 i = i := by
    induction k with
    | zero => simp [s]
    | succ k ih =>
      obtain ⟨e,f,prior⟩ := ih (by omega)
      rw [loop_succ]
      simp only [setSelf,Cost.bind,edit,write,Array.size_setIfInBounds,e,f,true_and]
      intro i hi
      rw [set_index _ _ _ _ (by omega),set_index _ _ _ _ (by omega)]
      by_cases eq : i = k
      · simp [eq]
      · simpa [eq] using prior i (by omega)
  obtain ⟨e,f,h⟩ := h n le_rfl
  exact ⟨⟨e,fun i hi => (h i hi).1⟩,⟨f,fun i hi => (h i hi).2⟩,fun _ _ => rfl⟩

def relink (σ : Equiv.Perm ℕ) (i j : ℕ) := (Equiv.swap i j).trans σ

theorem splice_valid (v : Valid A n σ) (hi : i < n) (hj : j < n) :
    Valid (splice ((i,j),A)).1 n (relink σ i j) := by
  let b := (A.1.setIfInBounds i (σ j)).setIfInBounds j (σ i)
  let c := (A.2.setIfInBounds (σ i) j).setIfInBounds (σ j) i
  have eq : (splice ((i,j),A)).1 = (b,c) := by
    have l : (Cost.read A.1 i 0).1 = σ i := v.left.2 i hi
    have m : (Cost.read A.1 j 0).1 = σ j := v.left.2 j hj
    simp only [splice,Cost.bind,edit,write,l,m,b,c]
  rw [eq]
  have hx := v.bound hi
  have hy := v.bound hj
  have h1 := v.left.1
  have h2 := v.right.1
  refine ⟨⟨by simp [b,h1],?_⟩,⟨by simp [c,h2],?_⟩,?_⟩
  · intro k hk
    simp only [b,relink,Equiv.trans_apply]
    rw [set_index _ _ _ _ (by simp [h1,hj]),set_index _ _ _ _ (by omega)]
    by_cases y : k = j
    · subst k; simp
    by_cases x : k = i
    · subst k; simp [y]
    simp [Equiv.swap_apply_def,x,y,v.left.2 _ hk]
  · intro k hk
    simp only [c,relink,Equiv.symm_trans_apply,Equiv.symm_swap]
    rw [set_index _ _ _ _ (by simp [h2,hy]),set_index _ _ _ _ (by omega)]
    by_cases y : k = σ j
    · subst k; simp
    by_cases x : k = σ i
    · subst k; simp [y]
    have x' : σ.symm k ≠ i := fun h => x (by simpa using congrArg σ h)
    have y' : σ.symm k ≠ j := fun h => y (by simpa using congrArg σ h)
    simp [Equiv.swap_apply_def,x,y,x',y',v.right.2 _ hk]
  · intro k hk
    simp [relink,Equiv.swap_apply_def,show k ≠ i by omega,show k ≠ j by omega,
      v.outside _ hk]

theorem detach_valid (v : Valid A n σ) (hi : i < n) :
    Valid (detach (i,A)).1 n (relink σ (σ.symm i) i) := by
  change Valid (splice ((atIndex A.2 i,i),A)).1 n _
  rw [v.right.2 _ hi]
  exact splice_valid v (v.bound' hi) hi

end GMP.Structures.Rings
