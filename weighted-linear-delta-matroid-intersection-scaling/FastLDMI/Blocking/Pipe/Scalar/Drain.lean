import FastLDMI.Blocking.Pipe.Scalar.Times

/-! A caller returns immediately upon a true message or a blocked producer. Its ledger contains its own batch followed by the drained lower stack. -/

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

theorem absorb_result (code : Controller w p) (rc : Receipt I K D Q)
    (g : w.size ≤ W)
    (h : Burst p L₀ cap cache s xs r us ys hard bill)
    (d : Tallied W L₀ (bill.stock cache) v₁ win bill₁ m
      (tour L₀ cap fuel child y₀ ys (bill.stock cache)))
    (endNow : (win || !hard) = true) :
    Tallied W L₀ cache (r,v₁) win (bill.join bill₁) (m+1)
      (tour L₀ cap (fuel+1) (.layer g rc code child) (s,y₀) xs cache) := by
  obtain ⟨q,e,f,t⟩ := pump_spec code rc h
  obtain ⟨l,y,u,b⟩ := d
  refine ⟨.send q l .done,?_,?_⟩
  · simpa using deliverJoin e y (deliverEmpty L₀ ((bill.join bill₁).stock cache))
  rw [tour]
  simp only [f,u,endNow,if_true,absorb,Bill.stock_join]
  exact ⟨trivial,absorb_time g t b⟩

theorem resume_result (code : Controller w p) (rc : Receipt I K D Q)
    (g : w.size ≤ W)
    (h : Burst p L₀ cap cache s xs r us ys true bill)
    (d : Tallied W L₀ (bill.stock cache) v₁ false bill₁ m
      (tour L₀ cap fuel child y₀ ys (bill.stock cache)))
    (a : Tallied W L₀ ((bill.join bill₁).stock cache) z₀ win bill₂ n
      (tour L₀ cap fuel (.layer g rc code child) (r,v₁) us ((bill.join bill₁).stock cache))) :
    Tallied W L₀ cache z₀ win ((bill.join bill₁).join bill₂) (m+1+n)
      (tour L₀ cap (fuel+1) (.layer g rc code child) (s,y₀) xs cache) := by
  obtain ⟨q,e,f,t⟩ := pump_spec code rc h
  obtain ⟨l,y,u,b⟩ := d
  obtain ⟨l',y',u',b'⟩ := a
  refine ⟨.send q l l',deliverJoin e y y',?_⟩
  rw [tour]
  rw [Bill.stock_join] at u' b'
  simp only [f,u,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,rerun,
    Bill.stock_join,u']
  exact ⟨trivial,again_time g t b b'⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
