import Rank2.Online.Address
import Mathlib.Data.Nat.Log

/-! Persistent search trees. A node carries the first key of its right
child. Reading or changing one entry visits a single root-to-leaf path;
changes construct new nodes only along that path. -/
set_option autoImplicit false
namespace Rank2.Online

inductive Tree (A : Type) where
  | nil
  | leaf (key : ℕ) (value : A)
  | fork (pivot : ℕ) (l r : Tree A)

namespace Tree
variable {A : Type} {n m i j : ℕ} {t : Tree A}

def depth : Tree A → ℕ
  | .nil => 0
  | .leaf _ _ => 1
  | .fork _ l r => max l.depth r.depth + 1

def read (i : ℕ) : Tree A → Run (Option A)
  | .nil => .step none 4
  | .leaf j v => .step (if i=j then some v else none) 8
  | .fork k l r =>
    let u := if i < k then read i l else read i r
    ⟨u.val,10+u.work,u.peak⟩

def put (i : ℕ) (v : A) : Tree A → Run (Tree A)
  | .nil => .step .nil 4
  | .leaf j a => .step (.leaf j (if i=j then v else a)) 10
  | .fork k l r =>
    if i < k then
      let u := put i v l
      ⟨.fork k u.val r,16+u.work,u.peak⟩
    else
      let u := put i v r
      ⟨.fork k l u.val,16+u.work,u.peak⟩

theorem read_cost (i : ℕ) (t : Tree A) :
    (read i t).work ≤ 10*t.depth+4 ∧ (read i t).peak = 0 := by
  induction t with
  | nil => exact ⟨le_rfl,rfl⟩
  | leaf => exact ⟨show 8 ≤ 14 by decide,rfl⟩
  | fork k l r hl hr =>
    simp only [read,depth]
    split <;> simp only [hl.2,hr.2,and_true] <;> omega

theorem put_cost (i : ℕ) (v : A) (t : Tree A) :
    (put i v t).work ≤ 16*t.depth+4 ∧ (put i v t).peak = 0 ∧
      (put i v t).val.depth = t.depth := by
  induction t with
  | nil => exact ⟨le_rfl,rfl,rfl⟩
  | leaf => exact ⟨show 10 ≤ 20 by decide,rfl,rfl⟩
  | fork k l r hl hr =>
    rw [put]
    split <;> simp only [depth,hl.2.1,hr.2.1,hl.2.2,hr.2.2,and_true] <;> omega

theorem read_put (i j : ℕ) (v : A) (t : Tree A) :
    (read j (put i v t).val).val =
      (read j t).val.map (fun a => if i=j then v else a) := by
  induction t with
  | nil => rfl
  | leaf k a =>
    simp only [read,put,Run.step]
    by_cases he : j=k <;> simp [he]
  | fork k l r hl hr =>
    by_cases hi : i<k <;> by_cases hj : j<k <;>
      simp only [put,read,hi,hj,↓reduceIte,hl,hr]
    · have he : i ≠ j := by omega
      simp [he]
    · have he : i ≠ j := by omega
      simp [he]

theorem present {i : ℕ} (v : A) (t : Tree A) (j : ℕ) (h : (read j t).val.isSome) :
    (read j (put i v t).val).val.isSome := by
  rw [read_put]
  exact Option.isSome_map.trans h

end Tree

/-- A complete table with the address encoding fixed at allocation. -/
structure Store (I A : Type) where
  index : I → ℕ
  one : Function.Injective index
  tree : Tree A
  full : ∀ i, (tree.read (index i)).val.isSome

namespace Store
variable {I A : Type} (t : Store I A)

def read (i : I) : Run A :=
  let r := t.tree.read (t.index i)
  ⟨r.val.get (t.full i),8+r.work,r.peak⟩

def put (i : I) (v : A) : Run (Store I A) :=
  let u := t.tree.put (t.index i) v
  ⟨⟨t.index,t.one,u.val,fun j => Tree.present _ _ _ (t.full j)⟩,12+u.work,u.peak⟩

theorem read_cost (i : I) :
    (t.read i).work ≤ 10*t.tree.depth+12 ∧ (t.read i).peak = 0 := by
  obtain ⟨hw,hp⟩ := Tree.read_cost (t.index i) t.tree
  exact ⟨by dsimp only [read]; omega,hp⟩

theorem put_cost (i : I) (v : A) :
    (t.put i v).work ≤ 16*t.tree.depth+16 ∧ (t.put i v).peak = 0 ∧
      (t.put i v).val.tree.depth = t.tree.depth := by
  obtain ⟨hw,hp,hd⟩ := Tree.put_cost (t.index i) v t.tree
  exact ⟨by dsimp only [put]; omega,hp,hd⟩

theorem read_eq (i : I) : (t.tree.read (t.index i)).val = some (t.read i).val :=
  (Option.some_get (t.full i)).symm

theorem read_put [DecidableEq I] (i j : I) (v : A) :
    ((t.put i v).val.read j).val = if i=j then v else (t.read j).val := by
  apply Option.some.inj
  rw [← read_eq]
  dsimp only [put]
  rw [Tree.read_put,read_eq,Option.map_some]
  simp only [t.one.eq_iff]

end Store
end Rank2.Online
