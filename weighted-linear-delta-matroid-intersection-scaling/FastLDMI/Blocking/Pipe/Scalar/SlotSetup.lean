import FastLDMI.Blocking.Pipe.Scalar.ProcedureSpec

/-! Build slot tables as parallel arrays. Row-valued entries are handles whose numerical contents remain delayed. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

structure Slot (I X K : Type) where
  used : Bool
  listed : Bool
  value : I → K
  key : X
  mask : Finset I
  cold : Option I
  bill : Option I

namespace Slot

def blank (a : X) : Slot I X K := ⟨false,false,0,a,∅,none,none⟩

def filled (i : I) : Slot I X K :=
  ⟨decide (i ∈ w.T),decide (i ∈ w.T ∧ i ∉ w.H),w.matrix i,
    w.plan.ord (w.plan.base i),∅,some i,if i ∈ w.T then some i else none⟩

def clear : List X → MM.Result (X → Slot I X K)
  | [] => ⟨blank,test1+store1+produce 1⟩
  | a::xs =>
    let t := clear xs
    ⟨Function.update t.value a (blank a),readNode 2+callWith 1+t.cost+
      fields 7+storeFields 7+produce 1⟩

def install (m : X → Slot I X K) : List I → MM.Result (X → Slot I X K)
  | [] => ⟨m,test1+produce 1⟩
  | i::xs =>
    let t := install m xs
    ⟨Function.update t.value (w.plan.ord i) (filled w i),
      readNode 2+callWith 3+t.cost+fetch1+2*fetch1+2*arith1+
      fields 3+fetch1+formNode 1+test1+formNode 1+storeFields 7+produce 1⟩

def seed :=
  let m := clear (I:=I) (K:=K) w.dex.indices
  let t := install w m.value w.dia.indices
  MM.Result.mk t.value (fetch1+callWith 1+m.cost+fetch1+callWith 3+t.cost+produce 1)

theorem clear_at {a : X} {xs : List X} (h : a ∈ xs) :
    (clear (I:=I) (K:=K) xs).value a = blank a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [clear]
    by_cases e : a = b
    · subst b;exact Function.update_self ..
    simp only [Function.update_of_ne e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem install_at (o : Function.Injective w.plan.ord) {i : I} {xs : List I}
    (m : X → Slot I X K) (h : i ∈ xs) :
    (install w m xs).value (w.plan.ord i) = filled w i := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [install]
    by_cases e : i = j
    · subst j;exact Function.update_self ..
    simp only [Function.update_of_ne (o.ne e)]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem install_else {a : X} (m : X → Slot I X K) (xs : List I)
    (h : ¬ ∃ i, w.plan.ord i = a) : (install w m xs).value a = m a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have n : a ≠ w.plan.ord i := fun e => h ⟨i,e.symm⟩
    simp only [install,Function.update_of_ne n,ih]

theorem seed_value (o : Function.Injective w.plan.ord) (a : X) :
    (seed w).value a = rowTable w.plan.ord (filled w) blank a := by
  simp only [seed,rowTable]
  split
  next h =>
    conv_lhs => rw [← h.choose_spec]
    exact install_at w o _ (w.dia.contains _)
  next h =>
    rw [install_else w _ _ h]
    exact clear_at (w.dex.contains a)

end Slot

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
