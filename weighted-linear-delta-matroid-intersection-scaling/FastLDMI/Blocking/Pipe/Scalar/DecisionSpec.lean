import FastLDMI.Blocking.Pipe.Scalar.Decide

/-! Proof of the complete deterministic prefix search on a compiled stack. Neither the successful position nor the time of its ideal trace is an argument of the computation. -/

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

theorem decision_bound {x y z w₁ n p : ℕ} (h : p ≤ Nat.clog 2 (n+2))
    (a : x ≤ 8*n+3) (b : y ≤ p*(w₁+searchStep)+searchDone) (c : z ≤ w₁) :
    searchSetup+x+y+z ≤ searchSetup+8*n+3+searchDone+searches n * (w₁+searchStep) := by
  have d := Nat.mul_le_mul_right (w₁+searchStep) h
  rw [searches,Nat.succ_mul (Nat.clog 2 (n+2))]
  omega

theorem decidePrefix_spec (axis : Axis I) (script : Script X K D W w₀.stack)
    (t : Test w₀ xs win bill) (p : Served win xs us)
    (e : 0 < limit) (f : totalGas L₀ limit w₀.clock bill ≤ budget) :
    Complete L₀ limit W axis.len us.length w₀.clock win (cutoff win xs us) bill
      (decidePrefix axis script L₀ limit budget us) := by
  obtain ⟨ts,h,d,j⟩ := locate t p L₀ e
  have l := narrow_length h
  obtain ⟨x,m,y,v⟩ := locateRun_spec axis script h e f j
    (show ts.length ≤ us.length+1 by simpa using l)
  obtain ⟨b,n,g,q,k⟩ := final_query L₀ e t p
  obtain ⟨a,z,r,c⟩ := restart_ok axis g e f q script
  simp only [decidePrefix,length_value,x]
  refine ⟨rfl,a,?_,?_,?_,?_⟩
  · rw [z];exact k
  · rw [List.length_cons,m];exact Nat.succ_le_succ d
  · intro u i;rcases List.mem_cons.mp i with rfl|o
    · exact r
    exact y _ o
  exact decision_bound d (length_time us) v c

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
