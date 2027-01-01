import FastLDMI.Blocking.Pipe.Scalar.ScanInput

/-! One real prefix experiment. The safety bound depends only on public sizes. Every repetition includes clearing the price table, constructing the prefix list and entering the compiled stack. -/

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

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {script : Script X K D W w₀.stack}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

open Control

def preparation := 2*arith1 + sendArgs 1 + sendArgs 2 + sendArgs 4 + returnArgs 1

def restart (axis : Axis I) (script : Script X K D W w₀.stack) (k limit budget : ℕ)
    (xs : List P) (i : ℕ) :=
  let t := invoke (freshCache K axis) ()
  let u := copyBefore i xs
  let v := tour k limit (guard limit w₀.clock budget) script w₀.init u.value t.value
  MM.Result.mk v.value (preparation+t.cost+u.cost+v.cost)

def runBound (width names num limit depth gas : ℕ) :=
  20*(names+1) + 14*num + 20 + perTest width limit depth gas

theorem restart_ok (axis : Axis I) (g : Range w₀ L₀ limit bill bill₁ n) (e : 0 < limit)
    (h : totalGas L₀ limit w₀.clock bill ≤ budget)
    (r : Query w₀ L₀ limit (xs.take index) win bill₁ n)
    (script : Script X K D W w₀.stack) :
    let x := restart axis script L₀ limit budget xs index
    x.value.answer = win ∧ x.value.cache = bill₁.columns ∧
    Regulated L₀ limit w₀.clock (totalGas L₀ limit w₀.clock bill) x.value.ledger ∧
    x.cost ≤ runBound W axis.len xs.length limit w₀.clock (totalGas L₀ limit w₀.clock bill) := by
  obtain ⟨z,a,f,b⟩ := experiment_ok g e h r script
  have d := invoke_time (freshCache K axis) ()
  have y := copy_time xs index
  simp only [restart,copy_value,invoke_value]
  refine ⟨z,a,f,?_⟩
  unfold experiment at b
  have t : preparation = 14 := by decide
  rw [t,runBound]
  omega

structure Interrogation (I D : Type) where
  position : ℕ
  record : List (Ledger I D)

def searchDone := test1 + test1 + pass1 + returnArgs 3
def searchStep := test1 + test1 + 2*arith1 + sendArgs 1 + fetch1 + test1 +
    arith1 + pair2 + arith1 + sendArgs 3 + 3*fetch1 + push1 + returnArgs 3

def locateRun (axis : Axis I) (script : Script X K D W w₀.stack) (k limit budget : ℕ)
    (data : List P) : ℕ → ℕ → ℕ → MM.Result (Interrogation I D)
  | 0,lo,_ => ⟨⟨lo,[]⟩,test1 + pass1 + returnArgs 3⟩
  | n+1,lo,hi =>
    if lo < hi then
      let r := restart axis script k limit budget data (midpoint lo hi)
      let ij := Conveyor.choose lo hi r.value.answer
      let v := locateRun axis script k limit budget data n ij.1 ij.2
      ⟨⟨v.value.position,r.value.ledger::v.value.record⟩,searchStep+r.cost+v.cost⟩
    else ⟨⟨lo,[]⟩,searchDone⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
