import FastLDMI.Blocking.Pipe.Scalar.Pull

/-! Closed synchronous replay interpreter. The clock sums the actual load, poll, accept, emit and return paths over just the substreams consumed. -/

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

variable {fn : P → R} {west east : List Q}
variable {events more : List (StageEvent I P Q R)} {endAt final : Option R}
open Control

def offload := askInput + returnArgs 1
def prepareStage := 2*fetch1 + 3*store1 + pair2

def scriptPrice : {P R : Type} → {τ : Tower I P R} → Script X K D W τ → Sheet τ → ℕ
  | _,_,_,.finish,_ => offload
  | _,_,_,.layer _ _ code d,l => prepareStage + linePrice code l.1 + scriptPrice d l.2

def Replay (d : Script X K D W τ) (s : R) (xs : List P) (win : Bool)
    (output : MM.Result (Sheet τ)) : Prop :=
  ∃ bill, Causal τ s xs win bill output.value ∧ output.cost = scriptPrice d output.value

def replayAllowance (W depth ticks : ℕ) :=
  offload + depth * prepareStage + (ticks+depth)*(120050*W)

variable {log : Sheet τ} {x y : MM.Result (Sheet τ)}

theorem script_allow (d : Script X K D W τ) (h : Causal τ s xs win bill log) :
    scriptPrice d log ≤ replayAllowance W τ.depth bill.ticks := by
  induction d generalizing win bill with
  | finish =>
    rw [scriptPrice]
    unfold replayAllowance;omega
  | @layer _ _ _ _ p v w b receipt code child ih =>
    rw [Causal] at h
    obtain ⟨_,_,_,e,g,rfl⟩ := h
    have m := e.line_allow code b
    have n := ih g
    rw [scriptPrice]
    simp only [replayAllowance,Tower.depth,Spool.Bill.join,Nat.add_mul,one_mul,Prod.eta] at n m ⊢
    omega

theorem replay_completes (d : Script X K D W τ) (h : Spool.Exact τ s xs win bill) :
    ∃ output, Replay d s xs win output ∧
      Causal τ s xs win bill output.value ∧
      output.cost ≤ replayAllowance W τ.depth bill.ticks := by
  obtain ⟨l,h⟩ := Causal.exists_of_exact h
  exact ⟨⟨l,scriptPrice d l⟩,⟨_,h,rfl⟩,h,script_allow d h⟩

theorem Replay.unique (d : Script X K D W τ)
    (h : Replay d s xs win x) (g : Replay d s xs win y) : x = y := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,e⟩ := g
  obtain ⟨_,_,f⟩ := a.unique c (.id ..)
  cases x
  cases y
  simp only at f b e
  subst_vars
  rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
