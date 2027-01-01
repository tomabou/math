import FastLDMI.Blocking.Pipe.Scalar.Rigid

/-! Synchronous replay is the unique execution that asks the next stage after every output. The row immediately suspends forever when the next stage reports success. -/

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
def Sheet : {P R : Type} → Tower I P R → Type
  | _,_,.endpt => Unit
  | _,_,.layer (O:=Q) (S:=R) (A:=P) _ v => (List (StageEvent I P Q R) × Option R) × Sheet v

def Causal : {P R : Type} → (τ : Tower I P R) → R → List P → Bool →
    Spool.Bill I → Sheet τ → Prop
  | _,_,.endpt,s,xs,win,bill,_ => EndTrace s xs win bill
  | _,_,.layer p v,s,xs,win,bill,log =>
      ∃ ys a b, Log p s.1 xs ys win a log.1.1 log.1.2 ∧
        Causal v s.2 ys win b log.2 ∧ bill = a.join b

theorem Causal.exists_of_exact (h : Spool.Exact τ s xs win bill) :
    ∃ log, Causal τ s xs win bill log := by
  induction τ generalizing win bill with
  | endpt => exact ⟨(),h⟩
  | layer p v ih =>
    change Spool.Link p (Spool.Exact v) _ _ _ _ at h
    cases h with
    | through r t =>
      obtain ⟨l,h⟩ := ih t
      obtain ⟨e,t,r⟩ := logExists r
      exact ⟨((e,t),l),_,_,_,r,h,rfl⟩

theorem Causal.unique {l u : Sheet τ} (h : Causal τ s xs win bill l)
    (g : Causal τ s us win bill₁ u) (e : Compatible win xs us) :
    xs = us ∧ bill = bill₁ ∧ l = u := by
  induction τ generalizing win bill bill₁ with
  | endpt =>
    change EndTrace _ _ _ _ at h g
    cases h <;> cases g <;> exact ⟨rfl,rfl,Subsingleton.elim (α:=Unit) ..⟩
  | layer p v ih =>
    cases s
    rw [Causal] at h g
    obtain ⟨_,_,_,r,d,rfl⟩ := h
    obtain ⟨_,_,_,q,k,rfl⟩ := g
    obtain ⟨y,rfl,b⟩ := ih d k (r.compare q e)
    obtain ⟨rfl,rfl,i,j⟩ := r.rigid q e y
    exact ⟨rfl,rfl,Prod.ext (Prod.ext i j) b⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
