import Rank2.OnlineLocal.Bag

/-! The control-state indices never use field elements. A unit of
`price n` includes threshold generation and a dictionary operation. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Online.Address Sparse

structure Charge {A : Type} (r : Run A) (u : ℕ) : Prop where
  work : r.work ≤ u
  peak : r.peak = 0

theorem Charge.weaken {A : Type} {r : Run A} {u v : ℕ} (h : Charge r u) (hu : u ≤ v) :
    Charge r v := ⟨h.work.trans hu,h.peak⟩

def price (n : ℕ) := 128*(Sparse.levels n+1)

theorem price_mono {n m : ℕ} (h : n ≤ m) : price n ≤ price m :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ (Sparse.levels_mono h))

theorem price_pos (n : ℕ) : 128 ≤ price n := by unfold price;omega

namespace Bag
variable {I : Type} [Address I]

theorem has_cost (s : Bag I) (i : I) : Charge (s.has i) (price (span I)) := by
  obtain ⟨he,hq,hp⟩ := thresholds_ok (span I)
  have ⟨hw,hh⟩ := Node.read_cost (Sparse.levels (span I)) (key i) s.root
  constructor <;> simp only [has,price,he,hp,hh,max_self]
  omega

theorem put_cost [DecidableEq I] (s : Bag I) (i : I) (b : Bool) :
    Charge (s.put i b) (price (span I)) := by
  obtain ⟨he,hq,hp⟩ := thresholds_ok (span I)
  have ⟨hw,hh⟩ := Node.read_cost (Sparse.levels (span I)) (key i) s.root
  have ⟨ht,hu⟩ := Node.edit_cost (if b then some i else none)
    (Sparse.levels (span I)) (key i) s.root
  constructor <;>
    simp only [put,touched,has,Run.bind,price,he,hp,hh,hu,max_self]
  omega

theorem list_cost (s : Bag I) :
    Charge s.list (price (span I)*s.count+16) := by
  have ⟨hw,hp⟩ := s.fit.scan_cost []
  refine ⟨hw.trans ?_,hp⟩
  rw [s.length,Nat.add_comm 16]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 64 ≤ 128))) _

end Bag

/-- A partial map. An absent entry is a single absent pointer.
The fallback value is supplied by the caller at the time of a read. -/
structure Memo (I A : Type) where
  root : Node A

namespace Memo
variable {I A : Type}

def empty (I A : Type) : Memo I A := ⟨.nil⟩

variable [Address I]
def read (s : Memo I A) (i : I) : Run (Option A) :=
  let q := thresholds (span I)
  let a := Node.read q.val (key i) s.root
  ⟨a.val,q.work+a.work+16,max q.peak a.peak⟩

def put (s : Memo I A) (i : I) (x : A) : Run (Memo I A) :=
  let q := thresholds (span I)
  let t := Node.edit (some x) q.val (key i) s.root
  ⟨⟨t.val⟩,q.work+t.work+16,max q.peak t.peak⟩

theorem read_cost (s : Memo I A) (i : I) : Charge (s.read i) (price (span I)) := by
  obtain ⟨he,hq,hp⟩ := thresholds_ok (span I)
  have ⟨hw,hh⟩ := Node.read_cost (Sparse.levels (span I)) (key i) s.root
  constructor <;> simp only [read,price,he,hp,hh,max_self]
  omega

theorem put_cost (s : Memo I A) (i : I) (v : A) :
    Charge (s.put i v) (price (span I)) := by
  obtain ⟨he,hq,hp⟩ := thresholds_ok (span I)
  have ⟨hw,hh⟩ := Node.edit_cost (some v) (Sparse.levels (span I)) (key i) s.root
  constructor <;> simp only [put,price,he,hp,hh,max_self]
  omega

def view (s : Memo I A) (i : I) := (s.read i).val

@[simp] theorem empty_view : (empty I A).view = fun _ => none := by
  funext i
  simp [view,empty,read]

theorem read_put [DecidableEq I] (s : Memo I A) (i j : I) (v : A) :
    ((s.put i v).val.read j).val = if j = i then some v else (s.read j).val := by
  simp only [put,read,(thresholds_ok _).1,
    Node.read_edit (some v) s.root _ _ _ (Bag.cap i) (Bag.cap j),Address.equal]

@[simp] theorem view_put [DecidableEq I] (s : Memo I A) (i : I) (v : A) :
    (s.put i v).val.view = Function.update s.view i (some v) := by
  funext j
  rw [view,read_put]
  by_cases h : j=i <;> simp [h,view]

def table (s : Memo I A) (f : I → A) (i : I) := (s.view i).getD (f i)

@[simp] theorem table_empty (f : I → A) : (empty I A).table f = f := by
  funext i
  simp [table]

@[simp] theorem table_put [DecidableEq I] (s : Memo I A) (i : I) (v : A) (f : I → A) :
    (s.put i v).val.table f = Function.update (s.table f) i v := by
  funext j
  by_cases h : j=i <;> simp [h,table]

end Memo
end Rank2.OnlineLocal
