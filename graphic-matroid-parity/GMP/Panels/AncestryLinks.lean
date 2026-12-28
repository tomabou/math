import GMP.Panels.AncestryBlock

/-!
# A constant-time successor along the Euler order

The head and sibling chains arise by prepending each index to the
current list at its parent. They require two writes per index.
-/

namespace GMP.Panels.Ancestry.Tree

variable {F : Tree} {x y k : ℕ} {xs : List ℕ}

theorem kidsTo_zero (F : Tree) (x : ℕ) : F.kidsTo x 0 = [] := rfl

theorem kidsTo_succ (F : Tree) (x k : ℕ) :
    F.kidsTo x (k+1) =
      if 0 < k ∧ F.parent k = x then k :: F.kidsTo x k else F.kidsTo x k := by
  by_cases e : 0 < k ∧ F.parent k = x <;>
    simp [kidsTo,List.range_succ,e]

def first (F : Tree) (x : ℕ) := (F.kids x).headD 0

def sibling (F : Tree) (i : ℕ) := (F.kidsTo (F.parent i) i).headD 0

inductive Linked (F : Tree) (x : ℕ) : List ℕ → Prop where
  | empty : Linked F x []
  | cons {y ys} (child : F.Child x y) (next : F.sibling y = ys.headD 0)
      (tail : Linked F x ys) : Linked F x (y::ys)

theorem linkedTo (F : Tree) (x : ℕ) (size : k ≤ F.size) : F.Linked x (F.kidsTo x k) := by
  induction k with
  | zero => exact .empty
  | succ k ih =>
    rw [kidsTo_succ]
    split
    next h =>
      exact .cons ⟨h.1,size,h.2⟩ (by rw [sibling,h.2]) (ih (by omega))
    · exact ih (by omega)

def following (x y : ℕ) : Token := if y = 0 then (false,x) else (true,y)

def advance (F : Tree) (t : Token) :=
  if t.1 then following t.2 (F.first t.2)
  else following (F.parent t.2) (F.sibling t.2)

def Follows (F : Tree) : Token → Word → Token → Prop
  | t, [], r => t = r
  | t, s::w, r => t = s ∧ F.Follows (F.advance s) w r

theorem Follows.append {t u v : Token} {a b : Word}
    (left : F.Follows t a u) (right : F.Follows u b v) : F.Follows t (a++b) v := by
  induction a generalizing t with
  | nil =>
    change t = u at left
    exact left.symm ▸ right
  | cons x xs ih =>
    rw [Follows] at left
    exact ⟨left.1,ih left.2⟩

theorem Linked.follow (l : F.Linked x xs)
    (walk : ∀ y, F.Child x y →
      F.Follows (true,y) (F.walk k y) (F.advance (false,y))) :
    F.Follows (following x (xs.headD 0)) (xs.flatMap (F.walk k)) (false,x) := by
  induction l with
  | empty => rfl
  | @cons y ys child next _ ih =>
    rw [List.flatMap_cons]
    have a := walk y child
    have e : F.advance (false,y) = following x (ys.headD 0) := by
      simp [advance,child.tab,next]
    rw [e] at a
    have b : following x ((y::ys).headD 0) = (true,y) := by simp [following,child.pos.ne']
    rw [b]
    exact a.append ih

theorem walk_follows (F : Tree) (valid : x < F.size) (fuel : F.height < F.rank x+k) :
    F.Follows (true,x) (F.walk k x) (F.advance (false,x)) := by
  induction k generalizing x with
  | zero => have := F.within x valid; omega
  | succ k ih =>
    rw [walk,Follows]
    have list : F.Linked x (F.kids x) := F.linkedTo x le_rfl
    have h := list.follow (k := k) fun _ e => ih e.valid (by have := e.lt; omega)
    have last : F.Follows (false,x) [(false,x)] (F.advance (false,x)) := ⟨rfl,rfl⟩
    exact ⟨rfl,h.append last⟩

theorem tour_follows (F : Tree) : F.Follows (true,0) F.tour (false,0) := by
  have h : F.advance (false,0) = (false,0) := by
    simp [advance,F.fixed,sibling,following,kidsTo_zero]
  rw [← h]
  exact F.walk_follows F.root (by omega)

end GMP.Panels.Ancestry.Tree
