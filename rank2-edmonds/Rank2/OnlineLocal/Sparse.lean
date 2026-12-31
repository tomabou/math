import Rank2.OnlineLocal.Cuts

/-! Sparse immutable radix trees. Thresholds are shared by all lookups
and updates. Each internal node stores two references, so one update
touches just the search path. The empty tree needs no allocation. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Sparse

inductive Node (A : Type) where
  | nil
  | leaf (x : A)
  | fork (left right : Node A)

namespace Node
variable {A : Type}

def left : Node A → Node A
  | .fork l _ => l
  | _ => .nil

def right : Node A → Node A
  | .fork _ r => r
  | _ => .nil

def point : Node A → Option A
  | .leaf a => some a
  | _ => none

def unit : Option A → Node A
  | .none => .nil
  | .some a => .leaf a

def join (l r : Node A) : Node A :=
  match l,r with
  | .nil,.nil => .nil
  | _,_ => .fork l r

@[simp] theorem left_join (l r : Node A) : (join l r).left = l := by cases l <;> cases r <;> rfl
@[simp] theorem right_join (l r : Node A) : (join l r).right = r := by cases l <;> cases r <;> rfl
@[simp] theorem point_unit (v : Option A) : (unit v).point = v := by cases v <;> rfl

def read : List ℕ → ℕ → Node A → Run (Option A)
  | [], _, t => .step t.point 6
  | k::l, i, t =>
    let u := if i < k then read l i t.left else read l (i-k) t.right
    ⟨u.val,u.work+16,u.peak⟩

def edit (v : Option A) : List ℕ → ℕ → Node A → Run (Node A)
  | [], _, _ => .step (unit v) 8
  | k::l,i,t =>
    if i < k then
      let u := edit v l i t.left
      ⟨join u.val t.right,u.work+26,u.peak⟩
    else
      let u := edit v l (i-k) t.right
      ⟨join t.left u.val,u.work+26,u.peak⟩

theorem read_cost (d i : ℕ) (t : Node A) :
    (read (cuts d) i t).work ≤ 16*d+6 ∧ (read (cuts d) i t).peak = 0 := by
  induction d generalizing i t with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ d ih =>
    simp only [cuts,read]
    split
    · have h := ih i t.left;exact ⟨by omega,h.2⟩
    · have h := ih (i-2^d) t.right;exact ⟨by omega,h.2⟩

theorem edit_cost (v : Option A) (d i : ℕ) (t : Node A) :
    (edit v (cuts d) i t).work ≤ 26*d+8 ∧ (edit v (cuts d) i t).peak = 0 := by
  induction d generalizing i t with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ d ih =>
    simp only [cuts,edit]
    split <;> simp only
    · have h := ih i t.left;exact ⟨by omega,h.2⟩
    · have h := ih (i-2^d) t.right;exact ⟨by omega,h.2⟩

theorem read_edit (v : Option A) (t : Node A) (d i j : ℕ) (hi : i < 2^d) (hj : j < 2^d) :
    (read (cuts d) j (edit v (cuts d) i t).val).val =
      if j = i then v else (read (cuts d) j t).val := by
  induction d generalizing i j t with
  | zero =>
    simp only [pow_zero] at hi hj
    simp only [cuts,read,edit,Run.step,point_unit,ite_eq_left (show j = i by omega)]
  | succ d ih =>
    rw [pow_succ] at hi hj
    simp only [cuts,read,edit]
    by_cases h : i < 2^d <;> by_cases k : j < 2^d <;>
      simp only [h,k,↓reduceIte,left_join,right_join]
    · exact ih _ _ _ h k
    · rw [ite_eq_right (show j ≠ i by omega)]
    · rw [ite_eq_right (show j ≠ i by omega)]
    rw [ih _ _ _ (by omega) (by omega)]
    simp only [show j-2^d = i-2^d ↔ j = i by omega]

end Node
end Rank2.OnlineLocal.Sparse
