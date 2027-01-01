import FastLDMI.Blocking.Pipe.Scalar.Restart

/-! Each midpoint comparison branches on the actual result of a fresh charged execution. The recursion follows the proved sequence of prefix tests and preserves all checkpoint logs. -/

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

theorem narrow_length (h : Narrow w₀ L₀ limit xs lo hi index times) :
    times.length ≤ hi-lo := by
  induction h with
  | leaf => exact Nat.zero_le _
  | @next lo hi ok b n u ts z q x ih =>
    cases ok <;> simp [Conveyor.choose,midpoint] at ih ⊢ <;> omega

def testCharge (W names n limit depth gas : ℕ) :=
  runBound W names n limit depth gas + searchStep

theorem locateRun_spec (axis : Axis I) (script : Script X K D W w₀.stack)
    (h : Narrow w₀ L₀ limit xs lo hi index times)
    (e : 0 < limit) (f : totalGas L₀ limit w₀.clock bill ≤ budget)
    (g : ∀ v ∈ times, Range w₀ L₀ limit bill v.1 v.2)
    (v : times.length ≤ fuel) :
    let r := locateRun axis script L₀ limit budget xs fuel lo hi
    r.value.position = index ∧ r.value.record.length = times.length ∧
    (∀ t ∈ r.value.record, Regulated L₀ limit w₀.clock
      (totalGas L₀ limit w₀.clock bill) t) ∧
    r.cost ≤ times.length * testCharge W axis.len xs.length limit w₀.clock
      (totalGas L₀ limit w₀.clock bill) + searchDone := by
  induction h generalizing fuel with
  | leaf =>
    cases fuel <;> simp [locateRun,searchDone,test1,pass1,returnArgs,store1]
  | @next lo hi ok b n u ts z q x ih =>
    cases fuel with
    | zero => simp at v
    | succ fuel =>
      have y : Range w₀ L₀ limit bill b n := g _ (List.mem_cons_self ..)
      obtain ⟨a,_,t,c⟩ := restart_ok axis y e f q script
      obtain ⟨h₁,h₂,h₃,k⟩ := ih (fun j l => g j (List.mem_cons_of_mem _ l))
        (Nat.le_of_succ_le_succ v)
      simp only [locateRun,if_pos z,a,h₁,h₂,List.length_cons]
      refine ⟨trivial,trivial,?_,?_⟩
      · intro j r;rcases List.mem_cons.mp r with rfl|m
        · exact t
        exact h₃ _ m
      rw [Nat.succ_mul]
      unfold testCharge at *
      omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
