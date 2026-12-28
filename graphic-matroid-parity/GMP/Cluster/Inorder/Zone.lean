import GMP.Cluster.Ancestors
import GMP.Cluster.Order.Invert

/-!
# An inorder index without a traversal stack

Leaves have odd positions. Each fork occupies the even position
immediately before its right child's first leaf. A cluster having
leaf range [a,b) occupies the inclusive interval [2a−1,2b−3].
-/

namespace GMP.Cluster.Inorder

open GMP.Cluster.Order

def key (m : Table) (i : ℕ) :=
  let u := atNode m i
  if u.left = 0 then 2*u.first-1 else 2*(atNode m u.right).first-2

def pos (s : Store) (i : ℕ) := key s.2.2.1 i

def Zone (s : Store) (i x : ℕ) :=
  2*(node s i).first-1 ≤ x ∧ x ≤ 2*(node s i).past-3

variable {N K H i j x y z : ℕ} {s : Store}

theorem pos_eq (s : Store) (i : ℕ) :
    pos s i = if (node s i).left = 0 then 2*(node s i).first-1
      else 2*(node s (node s i).right).first-2 := rfl

theorem Zone.up (hz : Zone s j x) (ha : ancestor s i j) : Zone s i x := by
  unfold Zone at hz ⊢
  unfold ancestor at ha
  omega

theorem Zone.valid (hz : Zone s i x) (h : Layout s N K H) (hi : Valid K i) :
    Valid K x := by
  obtain ⟨a,_,b⟩ := h.range _ hi
  have count := h.count
  unfold Zone at hz
  unfold Valid
  omega

theorem Zone.between (a : Zone s i x) (b : Zone s i z) (l : x ≤ y) (r : y ≤ z) :
    Zone s i y := ⟨a.1.trans l,r.trans b.2⟩

theorem Zone.root (h : Layout s N K H) (hx : Valid K x) : Zone s K x := by
  have l : (node s K).first = 1 := congrArg Prod.fst h.full
  have r : (node s K).past = N+1 := congrArg Prod.snd h.full
  unfold Zone
  rw [l,r]
  exact ⟨hx.1,hx.2.trans_eq (by rw [h.count]; omega)⟩

theorem fork_pos (q : Split s K i) :
    pos s i = 2*(node s (node s i).right).first-2 := by
  rw [pos_eq,ite_eq_right (Nat.ne_of_gt q.left.1)]

theorem leaf_pos (h : Layout s N K H) (hi : Valid N i) :
    pos s i = 2*(node s i).first-1 := by
  rw [pos_eq,ite_eq_left (h.leaf i hi).1]

theorem zone_leaf (h : Layout s N K H) (hi : Valid N i) (hz : Zone s i x) :
    x = pos s i := by
  rw [leaf_pos h hi]
  have a := (h.leaf _ hi).2.2
  unfold Zone at hz
  omega

theorem zone_pos (h : Layout s N K H) (hi : Valid K i) : Zone s i (pos s i) := by
  unfold Zone
  rcases le_or_gt i N with small|big
  · have v : Valid N i := ⟨hi.1,small⟩
    rw [leaf_pos h v,(h.leaf _ v).2.2]
    omega
  have q := h.junction i big hi.2
  have a := (h.range _ q.left).2.1
  have b := (h.range _ q.right).2.1
  rw [fork_pos q,← q.first,← q.past,← q.join]
  rw [← q.join] at b
  omega

theorem Zone.left (hz : Zone s i x) (q : Split s K i) (lt : x < pos s i) :
    Zone s (node s i).left x := by
  rw [fork_pos q] at lt
  unfold Zone at hz ⊢
  rw [q.first,q.join]
  omega

theorem Zone.right (hz : Zone s i x) (q : Split s K i) (lt : pos s i < x) :
    Zone s (node s i).right x := by
  rw [fork_pos q] at lt
  unfold Zone at hz ⊢
  rw [q.past]
  omega

end GMP.Cluster.Inorder
