import FastLDMI.Blocking.Pipe.Tier.LitePowered

/-! The sharp global bound on nontrivial combinations applies before supplementing the physical tower by its terminal source charges. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {μ : List X} {p : Ports X} {hs : List (Finset I)} {q : Memo.Link X I K}
    {D : Type} {asks : List (Bid D I K)} {out : Ending D q}
    {R : Finset I} {hit : Bool} {cap width quota : ℕ} {σ : ℕ → X}
    {x₀ y₀ : Spool.Bill I} {r : q.Queue} {z : ℕ}

variable {d : Memo.Link X I K} {stamp : ℕ → X} {bids : List (Bid D I K)} {out : Ending D d}

theorem amplified (g : Cascade A S c μ p cap L hs d)
    (h : Guide A S L) (v : Palette A S L c.base)
    (l : Sockets c μ p cap) (s : Stamps μ bids.length stamp)
    (n : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (t : Scan c.row S L stamp d d.first c.base bids out) :
    ∃ loads a n, Timed true c A S L μ p cap hs stamp bids out loads a ∧
      a.full ≤ 100 * out.volume (L \ S) c.base hs.length ∧
      Test (lead true A S c μ p L hs stamp) (taken out) out.winner.isSome (markTime a n) ∧
      n ≤ serialBudget (out.volume (L \ S) c.base hs.length) := by
  have r := t.feed v l s (by omega)
  have e := t.log.2.1
  have m : Feed A S L (invoices (L \ S) c.base out.paid) c μ
      (out.volume (L \ S) c.base hs.length) (2 * out.size)
        d out.next out.paid out.winner.isSome := by
    refine ⟨r.active,r.paid,r.history,r.contract,r.labels,?_⟩
    unfold serialBudget Ending.volume
    omega
  obtain ⟨loads,a,q,y,b,k,i,j,w,x,u,r₁⟩ := powered t g m le_rfl (t.storage n)
  refine ⟨_,_,q,⟨y,b,t.valid g.sound h v,k,(trigger t).1,i,j,w⟩,?_,u,r₁⟩
  unfold Ending.volume
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

