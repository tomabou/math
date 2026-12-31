import Rank2.OnlineLocal.MeterRun
import Rank2.UniformForest.State
import Rank2.OnlineLocal.Records
import Rank2.OnlineLocal.Slots
import Rank2.History.Answer

/-! The shelf has two finite dictionaries. Their default entries also
serve addresses outside the allocated prefix in the mathematical model.
The operating code checks every update against the capacity N. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online UniformForest Local Local.History

def width (k : ℕ) := 64*k^4
def capacity (k : ℕ) := 2*k^2*k

/-- An unoccupied shelf has constant-size metadata. Its first use
initializes the stamp vector, charged against the first dense pass.
Subsequent calls keep the stamps together with the physical forest. -/
structure Archive (m p : ℕ) where
  record : Option (UniformForest.State m p)

namespace Archive
variable {m p : ℕ}

def empty (m p : ℕ) : Archive m p := ⟨none⟩
def save (u : UniformForest.State m p) : Archive m p := ⟨some u⟩

def saved (a : Archive m p) : Saved m p :=
  match a.record with
  | none => Saved.empty m p
  | some u => u.saved

noncomputable def model (a : Archive m p) := a.saved.model

@[simp] theorem model_empty (m p : ℕ) : (empty m p).model = Forest.Memory.empty m p :=
  Saved.model_empty m p

def restore (a : Archive m p) : Run (UniformForest.State m p) :=
  match a.record with
  | none => UniformForest.State.empty m p
  | some s => Run.step s 4

theorem restore_ok (a : Archive m p) :
    a.restore.val.model = a.model ∧ a.restore.work ≤ 32*(m+1) ∧ a.restore.peak = 0 := by
  rcases a with ⟨_|s⟩
  · have h := UniformForest.State.empty_ok m p
    exact ⟨h.1.trans (model_empty m p).symm, h.work, Nat.eq_zero_of_le_zero h.peak⟩
  exact ⟨rfl,by change 4 ≤ _; omega,rfl⟩

end Archive

structure Drawer (m k : ℕ) where
  table : Seats m (width k)
  mem : Archive (width k) 2

structure Clerk (m : ℕ) where
  level : ℕ
  base : ℕ
  offset : Bag (Fin m)
  visits : ℕ

abbrev Box (N : ℕ) (A : Type) := Memo (Fin (N+1)) A

structure Stock (m k N : ℕ) where
  size : ℕ
  owners : Box N (Clerk m)
  cells : Box N (Drawer m k)

variable {m k N : ℕ} {A : Type} {B : Type*}
noncomputable def Drawer.spec (v : Drawer m k) : Cell m k := ⟨v.table.spec,v.mem.model⟩
noncomputable def Clerk.spec (v : Clerk m) : Owner m :=
  ⟨v.level,v.base,v.offset.view,v.visits⟩

namespace Box
def get (s : Box N A) (d : A) (i : ℕ) : Run A :=
  if h : i ≤ N then chain (s.read ⟨i,Nat.lt_succ_of_le h⟩) fun o => .step (o.getD d) 12
  else .step d 12

def set (s : Box N A) (i : ℕ) (v : A) : Run (Box N A) :=
  if h : i ≤ N then chain (s.put ⟨i,Nat.lt_succ_of_le h⟩ v) fun t => .step t 12
  else .step s 12

def display (s : Box N A) (d : A) (f : A → B) (i : ℕ) := f (s.get d i).val

theorem get_cost (s : Box N A) (d : A) (i : ℕ) :
    Charge (s.get d i) (price (N+1)+28) := by
  unfold get
  split
  · exact (s.read_cost _).chain (Charge.step _ _)
  exact (Charge.step _ _).weaken (by omega)

theorem set_cost (s : Box N A) (i : ℕ) (v : A) :
    Charge (s.set i v) (price (N+1)+28) := by
  unfold set
  split
  · exact (s.put_cost _ _).chain (Charge.step _ _)
  exact (Charge.step _ _).weaken (by omega)

@[simp] theorem display_empty (d : A) (f : A → B) :
    display (N:=N) (.empty _ _) d f = fun _ => f d := by
  funext i
  unfold display get
  split
  · rename_i h
    change f (((Memo.empty (Fin (N+1)) A).view ⟨i,by omega⟩).getD d) = f d
    rw [Memo.empty_view]
    rfl
  rfl

theorem display_set (s : Box N A) (d v : A) (f : A → B) (i : ℕ) (h : i ≤ N) :
    (s.set i v).val.display d f = Function.update (s.display d f) i (f v) := by
  funext j
  rw [set,dite_eq_left h]
  by_cases he : j = i
  · subst j
    rw [Function.update_self,display,get,dite_eq_left h]
    change f (((s.put ⟨i,Nat.lt_succ_of_le h⟩ v).val.read ⟨i,Nat.lt_succ_of_le h⟩).val.getD d) = f v
    simp [Memo.read_put]
  rw [Function.update_of_ne he,display,display,get,get]
  split
  · rename_i hj
    change f (((s.put ⟨i,Nat.lt_succ_of_le h⟩ v).val.read ⟨j,Nat.lt_succ_of_le hj⟩).val.getD d) =
      f ((s.read ⟨j,Nat.lt_succ_of_le hj⟩).val.getD d)
    simp [Memo.read_put,he]
  rfl

end Box

namespace Stock

def defaultOwner (m k : ℕ) : Clerk m := ⟨0,0,.empty _,k⟩
def blank (m k : ℕ) : Drawer m k := ⟨.empty _ _,.empty _ _⟩
def init (m k N : ℕ) : Stock m k N := ⟨1,.empty _ _,.empty _ _⟩

noncomputable def spec (s : Stock m k N) : Shelf m k :=
  ⟨s.size,s.owners.display (defaultOwner m k) Clerk.spec,s.cells.display (blank m k) Drawer.spec⟩

@[simp] theorem spec_init (m k N : ℕ) : (init m k N).spec = Shelf.init m k := by
  rw [spec,init,Box.display_empty,Box.display_empty]
  simp [Shelf.init,defaultOwner,blank,Clerk.spec,Drawer.spec,Cell.blank,width,slots]

def item (s : Stock m k N) (i : ℕ) : Run (Clerk m) := s.owners.get (defaultOwner m k) i
def cell (s : Stock m k N) (i : ℕ) : Run (Drawer m k) := s.cells.get (blank m k) i

@[simp] theorem item_val (s : Stock m k N) (i : ℕ) : (s.item i).val.spec = s.spec.item i := rfl
@[simp] theorem cell_val (s : Stock m k N) (i : ℕ) : (s.cell i).val.spec = s.spec.cell i := rfl

theorem item_cost (s : Stock m k N) (i : ℕ) :
    Charge (s.item i) (price (N+1)+28) := Box.get_cost _ _ _
theorem cell_cost (s : Stock m k N) (i : ℕ) :
    Charge (s.cell i) (price (N+1)+28) := Box.get_cost _ _ _

end Stock
end Rank2.OnlineLocal
