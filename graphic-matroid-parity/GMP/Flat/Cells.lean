import GMP.Flat.Wiring

/-!
# Exact scalar costs for flat arrays

The reduction reads and writes individual indices and flags.
Here equality with the record cost holds without a scaling constant.
The length comparison follows from equality of event lists.
-/

namespace GMP.Flat

open GMP.Execution GMP.Execution.ScalarTrace GMP.Cost

variable {F X : Type}

structure Single (F X : Type) where
  format : Format F false X
  width : format.width = 1

namespace Single

def index : Single F ℕ := ⟨.index,rfl⟩
def bit : Single F Bool := ⟨.bit,rfl⟩

theorem access (d : Single F X) (x : X) (e : Event) :
    d.format.access e x = op e x := by
  rw [Format.access_eq,d.width]
  rfl

theorem writes (d : Single F X) (a : Array X) (i : ℕ) (x : X) :
    ScalarTrace.set d.format a i x = op .store (a.setIfInBounds i x) := by
  rw [ScalarTrace.set,d.access]
  rfl

theorem rows (d : Single F X) (x : X) (n : ℕ) :
    fillCells d.format x n = Execution.fill x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fillCells,ih,d.access]
    rfl

end Single

/-- Both the index operator and its scalar run are fixed in syntax. -/
structure Binary {X : Type} (f : ℕ → ℕ → Run X) where
  op : Index X
  correct : ∀ i j, erase (op.run i j) = f i j

namespace Binary

def lt : Binary Cost.lt := ⟨.lt,fun _ _ => rfl⟩
def le : Binary Cost.le := ⟨.le,fun _ _ => rfl⟩
def eq : Binary Cost.eq := ⟨.eq,fun _ _ => rfl⟩
def add : Binary Cost.add := ⟨.add,fun _ _ => rfl⟩
def sub : Binary Cost.sub := ⟨.sub,fun _ _ => rfl⟩
def mul : Binary Cost.mul := ⟨.mul,fun _ _ => rfl⟩
def div : Binary Cost.div := ⟨.div,fun _ _ => rfl⟩
def mod : Binary Cost.mod := ⟨.mod,fun _ _ => rfl⟩

end Binary

end GMP.Flat
