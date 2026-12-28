import GMP.Cluster.Spec

/-!
# Local rules for a binary preorder traversal

A node's children cover its interval except for the first point.
The local rules imply the unique parent of every nonroot node,
connectivity to the root, and the fundamental cut of every edge.
-/

namespace GMP.Cluster

/-- Parent, left child, right child, open right endpoint. -/
abbrev Cell := ℕ × ℕ × ℕ × ℕ

namespace Cell

def parent (x : Cell) := x.1
def left (x : Cell) := x.2.1
def right (x : Cell) := x.2.2.1
def past (x : Cell) := x.2.2.2

end Cell

abbrev Shape := ℕ → Cell

def points (f : Shape) (x y : ℕ) :=
  0 < y ∧ (y = (f x).left ∨ y = (f x).right)

def Rule (f : Shape) (x : ℕ) :=
  let a := f x
  (a.left = 0 ∧ a.right = 0 ∧ a.past = x+1) ∨
  (a.left = x+1 ∧ x+1 < a.past ∧ (f (x+1)).parent = x ∧
    ((a.right = 0 ∧ (f (x+1)).past = a.past) ∨
     (a.right = (f (x+1)).past ∧ x+1 < a.right ∧ a.right < a.past ∧
      (f a.right).parent = x ∧ (f a.right).past = a.past)))

structure Rooted (V : ℕ) (f : Shape) : Prop where
  size : 2 ≤ V
  root : (f 1).parent = 0
  final : (f 1).past = V+1
  bounds : ∀ x, Valid V x → x < (f x).past ∧ (f x).past ≤ V+1
  rules : ∀ x, Valid V x → Rule f x

namespace Rooted

variable {V x y z : ℕ} {f : Shape}

theorem enters (h : Rooted V f) (hx : Valid V x) (child : points f x y) :
    x < y ∧ y < (f x).past ∧ (f y).parent = x ∧ (f y).past ≤ (f x).past := by
  obtain ⟨pos,either⟩ := child
  rcases h.rules x hx with ⟨a,b,_⟩|⟨l,lt,p,⟨r,q⟩|⟨r,a,b,c,d⟩⟩
  · omega
  · obtain rfl : y = x+1 := by omega
    exact ⟨Nat.lt_succ_self _,lt,p,q.le⟩
  rcases either with e|e
  · rw [e,l]
    exact ⟨Nat.lt_succ_self _,lt,p,by omega⟩
  rw [e]
  exact ⟨by omega,b,c,d.le⟩

theorem covers (h : Rooted V f) (hx : Valid V x) (lo : x < y) (hi : y < (f x).past) :
    ∃ z, points f x z ∧ z ≤ y ∧ y < (f z).past := by
  rcases h.rules x hx with ⟨_,_,no⟩|⟨l,_,_,⟨_,eq⟩|⟨r,lt,_,_,eq⟩⟩
  · omega
  · exact ⟨x+1,⟨by omega,.inl l.symm⟩,by omega,hi.trans_eq eq.symm⟩
  by_cases below : y < (f (x+1)).past
  · exact ⟨x+1,⟨by omega,.inl l.symm⟩,by omega,below⟩
  exact ⟨(f x).right,⟨by omega,.inr rfl⟩,by omega,hi.trans_eq eq.symm⟩

theorem parents (h : Rooted V f) {x : ℕ} (hx : Valid V x) (lo : x < y) (hi : y < (f x).past) :
    x ≤ (f y).parent ∧ (f y).parent < y ∧ points f (f y).parent y ∧
    (f y).past ≤ (f x).past := by
  obtain ⟨z,child,le,lt⟩ := h.covers hx lo hi
  obtain ⟨gt,_,p,q⟩ := h.enters hx child
  rcases le.eq_or_lt with rfl|after
  · rw [p]
    exact ⟨le_rfl,gt,child,q⟩
  have up := (h.bounds _ hx).2
  have hz : Valid V z := ⟨child.1,by omega⟩
  obtain ⟨a,b,c,d⟩ := h.parents hz after lt
  exact ⟨gt.le.trans a,b,c,d.trans q⟩
termination_by y-x
decreasing_by omega

theorem parent (h : Rooted V f) (hy : Valid V y) (gt : 1 < y) :
    Valid V (f y).parent ∧ (f y).parent < y ∧ points f (f y).parent y := by
  have hr : Valid V 1 := ⟨le_rfl,Nat.le_trans (by decide) h.size⟩
  obtain ⟨a,b,c,_⟩ := h.parents hr gt (by rw [h.final]; exact Nat.lt_succ_of_le hy.2)
  exact ⟨⟨a,b.le.trans hy.2⟩,b,c⟩

theorem points_iff (h : Rooted V f) (hx : Valid V x) (hy : Valid V y) (gt : 1 < y) :
    points f x y ↔ (f y).parent = x := by
  refine ⟨fun p => (h.enters hx p).2.2.1,?_⟩
  rintro rfl
  exact (h.parent hy gt).2.2

theorem single (h : Rooted V f) (hx : Valid V x) (hy : Valid V y) (gt : 1 < y) :
    (¬ (inside (x,(f x).past) y ↔ inside (x,(f x).past) (f y).parent)) ↔ x = y := by
  obtain ⟨hp,earlier,_⟩ := h.parent hy gt
  have bound := (h.bounds x hx).1
  by_cases eq : x = y
  · subst x
    simp [inside,bound,earlier.not_ge]
  have down (yes : x ≤ y ∧ y < (f x).past) : x ≤ (f y).parent :=
    (h.parents hx (lt_of_le_of_ne yes.1 eq) yes.2).1
  have up (yes : x ≤ (f y).parent ∧ (f y).parent < (f x).past) : y < (f x).past := by
    have less := (h.enters hp (h.parent hy gt).2.2).2.1
    rcases yes.1.eq_or_lt with rfl|lt
    · exact less
    exact less.trans_le (h.parents hx lt yes.2).2.2.2
  unfold inside
  simp only
  exact iff_of_false (fun bad => bad ⟨fun a => ⟨down a,earlier.trans a.2⟩,
    fun b => ⟨b.1.trans earlier.le,up b⟩⟩) eq

theorem root_path (h : Rooted V f) (P : ℕ → Prop) (start : P 1)
    (step : ∀ y, Valid V y → 1 < y → P (f y).parent → P y) (x) (hx : Valid V x) : P x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases hx.1.eq_or_lt with rfl|lt
    · exact start
    have p := h.parent hx lt
    exact step x hx lt (ih _ p.2.1 p.1)

end Rooted
end GMP.Cluster
