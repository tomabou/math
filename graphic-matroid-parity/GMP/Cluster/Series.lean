import GMP.Tree.Sorted
import GMP.Shell.Fill

/-!
# Scattering the DFS interval ends

There is one record for each starting rank. The table is dense even
when completion edges or isolated original vertices are present.
-/

namespace GMP.Cluster

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Input := ℕ × Array Tree.Row

def assign (a : Array Tree.Row) (i : ℕ) (b : Array ℕ) :=
  Cost.bind (Cost.read a i Tree.blank) fun t =>
  branch (ret t.1) (fun _ => Cost.write b t.2.1 t.2.2) (fun _ => ret b)

def scatter (d : Input) :=
  Cost.bind (size d.2) fun c =>
  Cost.bind (alloc d.1 0) fun b =>
  loop c (assign d.2) b

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedAssign : Checked F (fun z : ℕ × (Input × ℕ) × Array ℕ =>
    keep z.2.1 (assign z.2.1.1.2 z.1 z.2.2)) := by
  unfold assign
  apply letKeep
  · certify_cost
  apply branchKeep
  · certify_cost
  · exact editKeep (.comp .fst .snd) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))
  exact .value (.comp .fst .snd)

theorem checkedScatter : Checked F (fun d => keep d (scatter d)) := by
  have sweep := checkedLoop (n := fun z : Input × ℕ => z.2)
    (body := fun i e => assign e.1.2 i) (.snd .arg) (checkedAssign (F := F))
  have start := Checked.extend (F := F) (X := Input × ℕ) .index
    (.fst (.fst .arg)) (.lit .index 0)
  unfold scatter
  apply letKeep
  · exact .size (.snd .arg)
  exact .output (.pipe start sweep) (.split .fst .arg)

end Syntax

structure Series (n : ℕ) (a : Array ℕ) : Prop where
  size : a.size = n
  low : ∀ i < n, i < load a i
  high : ∀ i < n, load a i ≤ n
  nested : ∀ i < n, ∀ j, i ≤ j → j < load a i → load a j ≤ load a i

variable {n : ℕ} {a : Array Tree.Row} {high : ℕ → ℕ}

theorem scatter_spec (h : Tree.Sorted n a high) :
    let z := scatter (n,a)
    Series n z.1 ∧ (∀ i < n, load z.1 i = high i) ∧
    z.2 ≤ 5+3*n+6*a.size := by
  let P := fun i (b : Array ℕ) => b.size = n ∧ ∀ j < i, ∀ x < n,
    Tree.row a j = (true,x,high x) → load b x = high x
  have start : P 0 (Array.replicate n 0) := ⟨Array.size_replicate,by simp⟩
  have step (i : ℕ) (_ : i < a.size) (b) (p : P i b) :
      P (i+1) (assign a i b).1 ∧ (assign a i b).2 ≤ 4 := by
    have get : (Cost.read a i Tree.blank).1 = Tree.row a i := rfl
    by_cases live : (Tree.row a i).1 = true
    · obtain ⟨x,hx,eq⟩ := h.active _ live
      simp only [assign,Cost.bind,branch,get,eq,ret,ite_true,Cost.write]
      refine ⟨⟨Array.size_setIfInBounds.trans p.1,?_⟩,le_rfl⟩
      intro j hj y hy seen
      rw [load_write _ _ _ _ (p.1.symm ▸ hx)]
      by_cases same : x = y
      · simp [same]
      have before : j < i := by
        by_contra! le
        obtain rfl : i = j := by omega
        exact same (congrArg (fun t : Tree.Row => t.2.1) (eq.symm.trans seen))
      exact (ite_eq_right same).trans (p.2 _ before _ hy seen)
    simp only [assign,Cost.bind,branch,get,ret,live]
    refine ⟨⟨p.1,?_⟩,by change 3 ≤ 4; decide⟩
    intro j hj x hx eq
    have ne : j ≠ i := by rintro rfl; exact live (congrArg Prod.fst eq)
    exact p.2 _ (by omega) _ hx eq
  obtain ⟨done,price⟩ := loop_bound P start step
  let z := scatter (n,a)
  have at_i (i : ℕ) (hi : i < n) : load z.1 i = high i := by
    obtain ⟨j,hj,seen⟩ := h.starts _ hi
    exact done.2 j hj i hi seen
  refine ⟨⟨done.1,?_,?_,?_⟩,at_i,?_⟩
  · intro i hi
    exact (h.lower i hi).trans_eq (at_i i hi).symm
  · intro i hi
    exact (at_i i hi).trans_le (h.upper i hi)
  · intro i hi j lo top
    have lt := top.trans_eq (at_i i hi)
    exact (at_i j (lt.trans_le (h.upper i hi))).trans_le
      ((h.child _ hi _ lo lt).trans_eq (at_i i hi).symm)
  simp only [scatter,Cost.bind,alloc,size]
  omega

end GMP.Cluster
