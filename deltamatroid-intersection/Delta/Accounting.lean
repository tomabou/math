module

public import Delta.ReadInput
public import Delta.Cells

/-! The integer and output part of the machine. Traversals below are
unrolled over a public enumeration. The two operations after a partial
sum are scalar addition and storing the result. -/
@[expose] public section

namespace Delta
namespace Accounting
open Finset
noncomputable section

variable {E A F : Type*} [Field F] [AddCommMonoid A]

def sumCells (term : E → Timed A) : List E → Timed A
  | [] => Timed.tick 0
  | i::is => (term i).bind fun x => (sumCells term is).bind fun y =>
      (Timed.tick (x+y)).bind Timed.tick

theorem sum_spec (term : E → Timed A) (f : E → A) {k : ℕ}
    (h : ∀ i, (term i).value = f i ∧ (term i).cost ≤ k) (s : List E) :
    (sumCells term s).value = (s.map f).sum ∧
    (sumCells term s).cost ≤ 1+(k+2)*s.length := by
  induction s with
  | nil => simp [sumCells,Timed.tick]
  | cons i s ih =>
    simp only [sumCells,Timed.tick,Timed.bind,List.map_cons,List.sum_cons,List.length_cons,ih.1,(h i).1]
    rw [Nat.mul_succ]
    exact ⟨trivial,by have := ih.2; have := (h i).2; omega⟩

variable [Fintype E]

theorem total_spec (term : E → Timed A) (f : E → A) {k : ℕ}
    (h : ∀ i, (term i).value = f i ∧ (term i).cost ≤ k) :
    (sumCells term univ.toList).value = ∑ i, f i ∧
    (sumCells term univ.toList).cost ≤ 1+(k+2)*Fintype.card E := by
  classical
  have hh := sum_spec term f h univ.toList
  rw [← List.sum_toFinset f univ.nodup_toList,toList_toFinset,length_toList,card_univ] at hh
  exact hh

def magnitude (w : E → ℤ) (i : E) : Timed ℕ :=
  (Timed.tick (w i)).bind fun x =>
    (Timed.tick (decide (x < 0))).bind fun neg =>
      if neg then Timed.tick (-x).toNat else Timed.ret x.toNat

def measure (w : E → ℤ) : Timed ℕ :=
  (sumCells (magnitude w) univ.toList).bind fun s => (Timed.tick (Fintype.card E+s)).bind Timed.tick

theorem measure_spec (I : Input E F) :
    (measure I.w).value = I.size ∧ (measure I.w).cost ≤ 5*Fintype.card E + 3 := by
  have h (i : E) : (magnitude I.w i).value = I.rho i ∧ (magnitude I.w i).cost ≤ 3 := by
    by_cases hi : I.w i < 0 <;> simp [magnitude,Timed.bind,Timed.tick,Timed.ret,hi,Input.rho] <;> omega
  have z := total_spec _ _ h
  simp only [measure,Timed.bind,Timed.tick,z.1,Input.size]
  exact ⟨trivial,by have := z.2; omega⟩

variable [DecidableEq E]

def weighted (w : E → ℤ) (Z : Finset E) (i : E) : Timed ℤ :=
  (Timed.tick (membership Z i)).bind fun flag =>
    (Timed.tick (decide (flag = true))).bind fun useWeight =>
      if useWeight then Timed.tick (w i) else Timed.ret 0

def score (w : E → ℤ) (Z : Finset E) : Timed ℤ :=
  sumCells (weighted w Z) univ.toList

theorem score_spec (I : Input E F) (Z : Finset E) :
    (score I.w Z).value = I.score Z ∧ (score I.w Z).cost ≤ 1+5*Fintype.card E := by
  have h (i : E) : (weighted I.w Z i).value = (if i ∈ Z then I.w i else 0) ∧
      (weighted I.w Z i).cost ≤ 3 := by
    by_cases hi : i ∈ Z <;> simp [weighted,membership,Timed.bind,Timed.tick,Timed.ret,hi]
  have he := total_spec _ _ h
  rw [sum_ite_mem,univ_inter] at he
  exact he

/-- Read a candidate reference and inspect its tag. No set contents
are compared or copied. The reference points to a membership array. -/
def tagged (o : Reply E) : Timed (Reply E) :=
  (Timed.tick o).bind fun ref =>
    match ref with
    | none => Timed.tick none
    | some Z => Timed.tick (some Z)

omit [Fintype E] [DecidableEq E] in
theorem tagged_eq (o : Reply E) : tagged o = ⟨o,2⟩ := by cases o <;> rfl

/-- Physical output. Copy each membership bit, then write the tag. -/
def emitArray (o : Reply E) : Timed (Option (E → Bool)) :=
  (tagged o).bind fun r =>
    match r with
    | none => Timed.tick none
    | some Z => (copyCells false (membership Z) univ.toList).bind fun f =>
        Timed.tick (some f)

theorem array_spec (o : Reply E) :
    (emitArray o).value = o.map membership ∧ (emitArray o).cost ≤ 2*Fintype.card E+3 := by
  cases o with
  | none => simp [emitArray,tagged_eq,Timed.bind,Timed.tick]
  | some Z =>
    simp only [emitArray,tagged_eq,copy_all,Timed.bind,Timed.tick]
    exact ⟨rfl,by omega⟩

/-- Mathematical interpretation of the answer produced by emitArray.
The filter defines the set denoted by the already written output array. -/
def denote (bits : Option (E → Bool)) : Reply E :=
  bits.map fun f => univ.filter fun i => f i

def emit (o : Reply E) : Timed (Reply E) :=
  let a := emitArray o
  ⟨denote a.value,a.cost⟩

theorem emit_spec (o : Reply E) : (emit o).value = o ∧ (emit o).cost ≤ 2*Fintype.card E+3 := by
  refine ⟨?_,(array_spec o).2⟩
  change denote (emitArray o).value = o
  rw [(array_spec o).1]
  cases o with
  | none => rfl
  | some Z =>
    refine congrArg some ?_
    ext i
    simp [membership]

end
end Accounting
end Delta
