import FastLDMI.Blocking.Pipe.Scalar.IndexSetup

/-! Tabulate the two socket pointers, keys and the inverse ordinary identifiers by scalar index arithmetic. -/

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

namespace Setup

def fill {I R : Type} [DecidableEq I] (f : I → MM.Result R) (init : I → R) :
    List I → MM.Result (I → R)
  | [] => ⟨init,test1+store1+produce 1⟩
  | i::xs =>
    let t := fill f init xs
    let y := f i
    ⟨Function.update t.value i y.value,
      readNode 2+callWith 3+t.cost+callWith 1+y.cost+store1+produce 1⟩

theorem fill_value (f : I → MM.Result R) (init : I → R) (o : Axis I) :
    (fill f init o.indices).value = fun i => (f i).value := by
  funext i
  suffices ∀ xs : List I, i ∈ xs → (fill f init xs).value i = (f i).value from
    this _ (o.contains i)
  intro xs h
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    by_cases e : i = j
    · subst j;simp [fill]
    simp only [fill,Function.update_of_ne e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem fill_cost (f : I → MM.Result R) (init : I → R) (o : Axis I)
    (b : ∀ i, (f i).cost ≤ n) :
    (fill f init o.indices).cost ≤ o.len*(n+30)+6 := by
  unfold Axis.len
  generalize o.indices = xs
  induction xs with
  | nil => simp only [fill];scalar_charges
  | cons i xs ih =>
    have c := b i
    simp only [fill,List.length_cons,Nat.add_mul,one_mul];scalar_charges

abbrev Fields (n cap : ℕ) := ℕ × Bank.Label n cap × Bank.Label n cap × Bank.Label n cap

def labelCell (i : Bank.Label n cap) : MM.Result (Fields n cap) :=
  ⟨(i.val,Bank.copies i,Bank.numbers n cap i.val,Bank.stampAt n cap i.val),
    fetch1+3*(fields 2+arith1+test1+arith1)+formNode 4+produce 1⟩

def labels (n cap : ℕ) := fill labelCell (fun i => (0,i,i,i)) (Bank.order n cap).axis.indices

theorem labels_value (n cap : ℕ) (i : Bank.Label n cap) :
    (labels n cap).value i =
      (i.val,Bank.copies i,Bank.numbers n cap i.val,Bank.stampAt n cap i.val) := by
  rw [labels,fill_value];rfl

theorem labels_cost (n cap : ℕ) : (labels n cap).cost ≤ Bank.size n cap*70+6 := by
  have g := fill_cost (fun i : Bank.Label n cap => labelCell i) (fun i => (0,i,i,i))
    (Bank.order n cap).axis (n:=40) (fun _ => by simp only [labelCell];scalar_charges)
  rw [Axis.length_eq,Fintype.card_fin] at g
  exact g

def rowCell (o : Arms.Dag.Order I) (h : DenseRow o) (cap : ℕ) (i : I) :
    MM.Result (Bank.Label (Fintype.card I) cap) :=
  ⟨Bank.ordinary cap ⟨o.key i,by rw [h i];exact (Bank.rank i).isLt⟩,
    fetch1+fields 2+2*arith1+produce 1⟩

def rows (o : Arms.Dag.Order I) (h : DenseRow o) (cap : ℕ) :=
  fill (rowCell o h cap) (fun _ => Bank.numbers _ _ 0) o.axis.indices

theorem rows_value (o : Arms.Dag.Order I) (h : DenseRow o) (cap : ℕ) (φ : I → I) :
    (rows o h cap).value = (Bank.machine o φ cap).ord := by
  rw [rows,fill_value]
  funext i
  change Bank.ordinary cap _ = Bank.ordinary cap (Bank.rank i)
  congr 1
  exact Fin.ext (h i)

theorem rows_cost (o : Arms.Dag.Order I) (h : DenseRow o) (cap : ℕ) :
    (rows o h cap).cost ≤ o.axis.len*45+6 :=
  fill_cost (rowCell o h cap) _ o.axis (n:=15) (fun _ => by simp only [rowCell];scalar_charges)

end Setup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
