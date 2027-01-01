import FastLDMI.Blocking.Pipe.Scalar.Program

/-! Linear-time bounds proved by induction on the same typed instruction tree used for execution. -/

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

namespace Program

theorem base (w : Zone I X K) (n : ℕ) : n ≤ n*w.size :=
  Nat.le_mul_of_pos_right n w.positive

theorem limit (p : Program w n f) (x : P) : p.time x ≤ n*w.size := by
  have z := w.positive
  induction p with
  | micro p h => exact (p.bounded _).trans h
  | access v => exact base w _
  | make v => exact base w _
  | expose v => exact (v.limit _).trans (base w _)
  | diagonal =>
    have t := w.backend.gather_cost w.dia w.H x
    rw [time];unfold Zone.size;omega
  | closure =>
    have t := collect_time (o:=w.plan.row) (T:=w.T) (φ:=x.1) (U:=x.2) K
    have g : w.plan.row.axis.len+1 ≤ w.size := w.row_bound
    rw [time];omega
  | pair _ _ h l =>
    rw [time,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (h _) (l _)) (base w _)
  | seq _ _ h l =>
    rw [time,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (h _) (l _)) (base w _)
  | bind _ _ h l =>
    rw [time,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (h _) (l _)) (base w _)
  | branch _ _ _ h l t =>
    rw [time]
    simp only [Nat.add_mul]
    split <;> have := h x <;> have := l x <;> have := t x <;> omega
  | opt _ _ _ h l t =>
    rw [time]
    simp only [Nat.add_mul]
    have := h x
    split
    · have := l x;omega
    next v _ => have := t (x,v);omega
  | cases a b c h l t =>
    rename_i P Q R J n m s test yes no
    rw [time]
    simp only [Nat.add_mul]
    have := h x
    cases test x with
    | inl v => simp only [Sum.elim_inl];have := l (x,v);omega
    | inr v => simp only [Sum.elim_inr];have := t (x,v);omega
  | cap _ b h => exact (h _).trans (Nat.mul_le_mul_right _ b)

theorem run_time (p : Program w n f) (x : P) : (p.run x).cost ≤ n*w.size :=
  p.limit x

def fixed {P Q : Type} {f : P → Q} (p : Micro.Code K n f) : Program w n f :=
  .micro p (base _ _)

def iLoop (w : Zone I X K) (n : ℕ)
    (p : Micro.Code K (n*(w.dia.len+1)) f) : Program w n f :=
  .micro p (Nat.mul_le_mul_left _ w.row_bound)

def xLoop (w : Zone I X K) (n : ℕ)
    (p : Micro.Code K (n*(w.dex.len+1)) f) : Program w n f :=
  .micro p (Nat.mul_le_mul_left _ w.slot_bound)

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
