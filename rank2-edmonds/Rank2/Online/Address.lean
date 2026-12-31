import Rank2.Machine
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-! Explicit keys for machine addresses. Subtypes keep the ambient key.
Only equality and order of the keys are needed for the dictionaries. -/
set_option autoImplicit false
namespace Rank2.Online

class Address (I : Type) where
  span : ℕ
  key : I → ℕ
  lt : ∀ i, key i < span
  inj : Function.Injective key

namespace Address
variable {I J : Type} [Address I] [Address J]

instance (n : ℕ) : Address (Fin n) := ⟨n, Fin.val, Fin.isLt, Fin.val_injective⟩
instance : Address Bool := ⟨2, fun b => if b then 1 else 0,
  by intro b;cases b <;> decide, by intro a b;cases a <;> cases b <;> decide⟩
instance : Address Unit := ⟨1, fun _ => 0, fun _ => by decide,
  fun _ _ _ => Subsingleton.elim ..⟩

instance : Address (Option I) where
  span := span I + 1
  key := fun
    | none => 0
    | some i => key i + 1
  lt := by rintro (_|i); exact Nat.zero_lt_succ _;exact Nat.succ_lt_succ (lt _)
  inj := by
    rintro (_|i) (_|j) e <;> simp at e ⊢
    exact inj e

instance : Address (I ⊕ J) where
  span := span I + span J
  key := Sum.elim key (fun j => span I + key j)
  lt := by
    rintro (i|j) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · exact (lt i).trans_le (Nat.le_add_right ..)
    exact Nat.add_lt_add_left (lt j) _
  inj := by
    rintro (i|i) (j|j) e <;> simp only [Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg Sum.inl (inj e)
    · have := lt i; omega
    · have := lt j; omega
    exact congrArg Sum.inr (inj (Nat.add_left_cancel e))

theorem mul_lt (i : I) (j : J) : span J * key i + key j < span J * (key i+1) := by
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left (lt j) _

theorem mul_mono {i i' : I} (hi : key i < key i') (j j' : J) :
    span J * key i + key j < span J * key i' + key j' :=
  (mul_lt i j).trans_le ((Nat.mul_le_mul_left _ hi).trans (Nat.le_add_right ..))

instance : Address (I × J) where
  span := span J * span I
  key := fun p => span J * key p.1 + key p.2
  lt := fun p => (mul_lt p.1 p.2).trans_le (Nat.mul_le_mul_left _ (lt p.1))
  inj := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ e
    dsimp only at e
    have h : key i=key i' := by
      rcases lt_trichotomy (key i) (key i') with h|h|h
      · exact ((mul_mono h j j').ne e).elim
      · exact h
      exact ((mul_mono h j' j).ne e.symm).elim
    rw [h] at e
    exact Prod.ext (inj h) (inj (Nat.add_left_cancel e))

instance subtype (p : I → Prop) : Address (Subtype p) :=
  ⟨span I,fun i => key i.val,fun i => lt i.val,fun _ _ e => Subtype.ext (inj e)⟩

@[simp] theorem equal {x y : I} : key x = key y ↔ x=y := inj.eq_iff

def before (i j : I) : Prop := key i ≤ key j
instance : DecidableRel (before (I:=I)) := fun _ _ => Nat.decLe ..
instance : IsTrans I before := ⟨fun _ _ _ => Nat.le_trans⟩
instance : Std.Antisymm (α := I) before := ⟨fun _ _ h e => inj (Nat.le_antisymm h e)⟩
instance : Std.Total (α := I) before := ⟨fun _ _ => Nat.le_total _ _⟩

end Address
open Address
variable {I : Type} [Address I]

def ordered (s : Finset I) := s.sort before

@[simp] theorem mem_ordered {s : Finset I} {i : I} : i ∈ ordered s ↔ i ∈ s :=
  Finset.mem_sort _

@[simp] theorem length_ordered (s : Finset I) : (ordered s).length = s.card :=
  Finset.length_sort _

theorem nodup_ordered (s : Finset I) : (ordered s).Nodup :=
  Finset.sort_nodup _ _

@[simp] theorem ordered_toFinset [DecidableEq I] (s : Finset I) :
    (ordered s).toFinset = s := Finset.sort_toFinset _ _

theorem pairwise_ordered (s : Finset I) : (ordered s).Pairwise (fun x y => key x < key y) := by
  have hp : (ordered s).Pairwise before := Finset.pairwise_sort _ _
  exact (hp.and (nodup_ordered s)).imp fun {x y} h =>
    lt_of_le_of_ne h.1 (mt equal.mp h.2)

end Rank2.Online
