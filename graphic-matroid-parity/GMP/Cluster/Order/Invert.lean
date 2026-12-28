import GMP.Cluster.Order.Rank

/-!
# Inverting a one-based permutation

Both the leaf order and the inorder keys use the same scalar program.
-/

namespace GMP.Cluster.Order

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode

def storeInverse (key : Generator ℕ) (j : ℕ) (a : Array ℕ) :=
  Cost.bind (Cost.add j 1) fun i =>
  Cost.bind (key i) fun k =>
  Cost.write a k i

def invert (n : ℕ) (key : Generator ℕ) :=
  Cost.bind (Cost.add n 1) fun cap =>
  Cost.bind (alloc cap 0) fun a =>
  loop n (storeInverse key) a

def readRank (m : Table) (e : ℕ) :=
  Cost.bind (Cost.read m e nullNode) fun r => ret r.first

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {g : E → Generator ℕ} {n : E → ℕ}

theorem readsRank : Reads F readRank := by unfold Reads; certify_cost

theorem checkedStoreInverse (h : Reads F g) : Checked F (fun z : ℕ × E × Array ℕ =>
    keep z.2.1 (storeInverse (g z.2.1) z.1 z.2.2)) := by
  unfold storeInverse
  apply letKeep
  · certify_cost
  apply letKeep
  · exact .input (.pair (.fst (.snd (.fst .arg))) (.snd .arg)) h
  exact editKeep (.comp .fst (.comp .fst .snd)) (.snd .arg) (.snd (.fst .arg))

theorem checkedInvert (hn : View F n) (h : Reads F g) :
    Checked F (fun x => keep x (invert (n x) (g x))) := by
  have init := Checked.extend (F := F) (X := E × ℕ) .index (.snd .arg) (.lit .index 0)
  have work := checkedLoop (body := fun j x => storeInverse (g x) j) hn (checkedStoreInverse h)
  unfold invert
  apply letKeep
  · exact .input hn (show Expr F (fun x : ℕ => Cost.add x 1) from by certify_cost)
  exact .pipe (.output init (.split .fst .arg)) work

end Syntax

structure Inverse (n : ℕ) (g : ℕ → ℕ) (a : Array ℕ) : Prop where
  perm : Permutes n g
  size : a.size = n+1
  zero : load a 0 = 0
  get : ∀ i, Valid n i → load a (g i) = i

variable {n c : ℕ} {g : ℕ → ℕ} {a : Array ℕ} {key : Generator ℕ}

theorem Inverse.right (h : Inverse n g a) {r : ℕ} (hr : Valid n r) :
    Valid n (load a r) ∧ g (load a r) = r := by
  obtain ⟨e,he,rfl⟩ := h.perm.onto _ hr
  rw [h.get _ he]
  exact ⟨he,rfl⟩

theorem invert_spec (h : Permutes n g) (get : ∀ i, Valid n i → (key i).1 = g i)
    (price : ∀ i, Valid n i → (key i).2 ≤ c) :
    Inverse n g (invert n key).1 ∧ (invert n key).2 ≤ 8+n*(c+9) := by
  let P := fun j (a : Array ℕ) =>
    a.size = n+1 ∧ load a 0 = 0 ∧ ∀ i, Valid j i → load a (g i) = i
  have init : P 0 (Array.replicate (n+1) 0) := by simp [P,load_replicate,Valid]; intros; omega
  have step (j) (hj : j < n) a (ha : P j a) :
      P (j+1) (storeInverse key j a).1 ∧ (storeInverse key j a).2 ≤ c+4 := by
    have v : Valid n (j+1) := ⟨Nat.succ_pos _,hj⟩
    have low := (h.maps _ v).1
    have up := (h.maps _ v).2
    have fit : g (j+1) < a.size := by rw [ha.1]; omega
    have cost := price _ v
    simp only [storeInverse,Cost.bind,Cost.add,Cost.write,get _ v]
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_,?_⟩,by omega⟩
    · rw [load_write _ _ _ _ fit,ite_eq_right (Nat.ne_of_gt low),ha.2.1]
    intro i hi
    rw [load_write _ _ _ _ fit]
    rcases hi.2.eq_or_lt with eq|lt
    · simp [eq]
    have w : Valid n i := ⟨hi.1,hi.2.trans hj⟩
    have ne : g (j+1) ≠ g i := fun eq => lt.ne' (h.injective v w eq)
    exact (ite_eq_right ne).trans (ha.2.2 _ ⟨hi.1,Nat.le_of_lt_succ lt⟩)
  obtain ⟨done,cost⟩ := loop_bound P init step
  simp only [invert,Cost.bind,Cost.add,alloc]
  refine ⟨⟨h,done.1,done.2.1,done.2.2⟩,?_⟩
  simp only [Nat.mul_add] at cost ⊢
  omega

end GMP.Cluster.Order
