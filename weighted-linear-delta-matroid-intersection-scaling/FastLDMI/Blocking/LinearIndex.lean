import FastLDMI.Blocking.SeqPack
import FastLDMI.Blocking.Access
import LDMI.Scale

/-!
Canonical order and inverse arrays of a scalar axis. Enumerate once,
using the index and the increasing counter as addresses. A rank array
is written linearly and no previous version is retained. The inverse
array is the packed enumeration. They transport the trie operations to
a tagged external scalar axis.
-/
namespace FastLDMI.Blocking.Emit
open LDMI Sparse MM

variable {V A : Type} [DecidableEq V] {n : ℕ}

def numberFrom : List V → ℕ → Result (V → ℕ)
  | [],_ => ⟨fun _ => 0,2+1+1⟩
  | i::L,k =>
    let r := numberFrom L (k+1)
    ⟨Function.update r.value i k,2+2+1+2+r.cost+1⟩

theorem numberFrom_cost (L : List V) (k : ℕ) :
    (numberFrom L k).cost = 4+8*L.length := by
  induction L generalizing k with
  | nil => rfl
  | cons i L ih => simp only [numberFrom,ih,List.length_cons]; omega

theorem numberFrom_value (L : List V) (k : ℕ) (x : V) (m : x ∈ L) :
    (numberFrom L k).value x = k+L.idxOf x := by
  induction L generalizing k with
  | nil => contradiction
  | cons i L ih =>
    by_cases h : i = x
    · subst i; simp [numberFrom]
    simp only [numberFrom,Function.update_of_ne (Ne.symm h),List.idxOf_cons_ne _ h,
      ih _ ((List.mem_cons.mp m).resolve_left (Ne.symm h))]
    omega

variable (a : Axis V)

def rankAt (x : V) : Fin a.len :=
  ⟨(numberFrom a.indices 0).value x,by
    rw [numberFrom_value _ _ _ (a.contains x),zero_add]
    exact List.idxOf_lt_length_iff.mpr (a.contains x)⟩

omit [DecidableEq V] in
theorem packedBound (i : Fin a.len) : i.val < (Seq.pack a.indices).value.size := by
  have e := congrArg List.length (Seq.pack_spec a.indices).1
  rw [Array.length_toList] at e
  rw [e]
  exact i.isLt

def columnAt (i : Fin a.len) : V := (Seq.pack a.indices).value[i.val]'(packedBound a i)

omit [DecidableEq V] in
theorem columnAt_eq (i : Fin a.len) : columnAt a i = a.indices.get i :=
  (Array.getElem?_eq_some_iff.mp (Seq.pack_get a.indices i)).choose_spec

theorem rankAt_eq (x : V) : (rankAt a x).val = a.indices.idxOf x := by
  simp [rankAt,numberFrom_value _ _ _ (a.contains x)]

def axisCode : Result (V ≃ Fin a.len) :=
  let p := numberFrom a.indices 0
  let g := Seq.pack a.indices
  ⟨{
    toFun := fun x => ⟨p.value x,(rankAt a x).isLt⟩
    invFun := fun i => g.value[i.val]'(packedBound a i)
    left_inv := by
      intro x
      change columnAt a (rankAt a x) = x
      have h := List.idxOf_lt_length_iff.mpr (a.contains x)
      rw [columnAt_eq]
      have e : rankAt a x = ⟨_,h⟩ := Fin.ext (rankAt_eq a x)
      rw [e,List.idxOf_get h]
    right_inv := by
      intro i; change rankAt a (columnAt a i) = i; rw [columnAt_eq]; exact Fin.ext ((rankAt_eq a _).trans (List.get_idxOf a.nodup i))
    },1+2+p.cost+1+g.cost+2⟩

theorem axisCode_work : (axisCode a).cost ≤ 22+23*a.len := by
  simp only [axisCode,numberFrom_cost,(Seq.pack_spec a.indices).2,Axis.len]
  omega

def peek (e : V ≃ Fin n) (t : V → A) (i : V) : Result A :=
  let r := lookup (t ∘ e.symm) (e i)
  ⟨r.value,1+2+r.cost⟩

def mark (e : V ≃ Fin n) (t : V → A) (i : V) (v : A) : Result (V → A) :=
  let r := edit (t ∘ e.symm) (e i) v
  ⟨r.value ∘ e,1+3+r.cost+1⟩

omit [DecidableEq V] in
theorem peek_value (e : V ≃ Fin n) (t : V → A) (i : V) :
    (peek e t i).value = t i := by simp [peek,lookup]

omit [DecidableEq V] in
theorem peek_le (e : V ≃ Fin n) (t : V → A) (i : V) :
    (peek e t i).cost ≤ price n + 3 := by
  have := lookup_le (t ∘ e.symm) (e i)
  have := price_le n
  simp only [peek]
  omega

theorem mark_value (e : V ≃ Fin n) (t : V → A) (i : V) (v : A) :
    (mark e t i v).value = Function.update t i v := by
  funext j
  by_cases m : j = i
  · subst j; simp [mark,edit]
  simp [mark,edit,Function.update_of_ne m,Function.update_of_ne (e.injective.ne m)]

omit [DecidableEq V] in
theorem mark_le (e : V ≃ Fin n) (t : V → A) (i : V) (v : A) :
    (mark e t i v).cost ≤ price n + 5 := by
  have := edit_le (t ∘ e.symm) (e i) v
  simp only [mark]
  omega

end FastLDMI.Blocking.Emit
