import FastLDMI.Blocking.Pipe.History

/-! Symbolic accounting for resumable prefix scans. A demanded column enters a single shared cache. The local threshold is tested against ticks plus L times new columns and whole-vector operations. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

structure Bill (I : Type) where
  ticks : ℕ
  full : ℕ
  columns : Finset I

namespace Bill

variable {a b d : Bill I}

def empty : Bill I := ⟨0,0,∅⟩
def tick : Bill I := ⟨1,0,∅⟩
def join (a b : Bill I) : Bill I :=
  ⟨a.ticks + b.ticks,a.full + b.full,a.columns ∪ b.columns⟩

def stock (C : Finset I) (a : Bill I) := C ∪ a.columns
def gas (L : ℕ) (C : Finset I) (a : Bill I) :=
  a.ticks + L * (a.full + (a.columns \ C).card)

@[simp] theorem join_empty (a : Bill I) : a.join empty = a := by
  simp [join,empty]

@[simp] theorem empty_join (a : Bill I) : empty.join a = a := by
  simp [join,empty]

theorem assoc (a b d : Bill I) : (a.join b).join d = a.join (b.join d) := by
  simp [join,Nat.add_assoc,union_assoc]

theorem comm (a b : Bill I) : a.join b = b.join a := by
  simp [join,Nat.add_comm,union_comm]

@[simp] theorem stock_empty (C : Finset I) : stock C empty = C := by simp [stock,empty]

theorem stock_join (C : Finset I) (a b : Bill I) :
    (a.join b).stock C = b.stock (a.stock C) := by
  simp [stock,join,union_assoc]

@[simp] theorem gas_empty (L : ℕ) (C : Finset I) : gas L C empty = 0 := by simp [gas,empty]

@[simp] theorem gas_tick (L : ℕ) (C : Finset I) : gas L C tick = 1 := by simp [gas,tick]

theorem gas_stock (L : ℕ) (C : Finset I) (a : Bill I) :
    a.gas L C + L*C.card = a.ticks + L * (a.full + (a.stock C).card) := by
  have f : a.stock C = (a.columns \ C) ∪ C := by
    ext i
    simp only [stock,mem_union,mem_sdiff]
    tauto
  have k : Disjoint (a.columns \ C) C := sdiff_disjoint
  rw [f,card_union_of_disjoint k]
  simp [gas,Nat.mul_add,Nat.add_assoc]

theorem gas_join (L : ℕ) (C : Finset I) (a b : Bill I) :
    (a.join b).gas L C = a.gas L C + b.gas L (a.stock C) := by
  have h := gas_stock L C (a.join b)
  rw [stock_join] at h
  change (a.join b).gas L C + _ = (a.ticks+b.ticks) + L*((a.full+b.full)+_) at h
  simp only [Nat.mul_add] at h
  have f := gas_stock L C a
  have g := gas_stock L (a.stock C) b
  rw [Nat.mul_add] at f g
  omega

theorem ticks_le (L : ℕ) (C : Finset I) (a : Bill I) : a.ticks ≤ a.gas L C :=
  Nat.le_add_right _ _

end Bill

end FastLDMI.Blocking.Route.Pipe.Spool
