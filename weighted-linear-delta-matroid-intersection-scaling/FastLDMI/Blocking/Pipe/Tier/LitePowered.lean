import FastLDMI.Blocking.Pipe.Tier.LiteTransit

/-! With terminal marks added, the same executed prefix is certified for both towers. The column set is unchanged. -/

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

open Memo.Novel
variable {d : Memo.Link X I K} {stamp : ℕ → X} {bids : List (Bid D I K)} {out : Ending D d}

theorem powered (z : Scan c.row S L stamp d d.first φ bids out)
    (g : Cascade A S c μ p cap L hs d)
    (f : Feed A S L U c μ quota width d out.next out.paid out.winner.isSome)
    (h : 2 * U.card + width + hs.length ≤ quota) (v : quota ≤ cap)
    :
    ∃ loads a n, Traversed A S c μ p cap L U width hs d out.next out.paid
      out.winner.isSome loads ∧
      Counted quota U hs loads ∧
      Test (traffic true A S c μ p L hs stamp) (taken out) out.winner.isSome a ∧
      a.columns ⊆ U ∧
      a.ticks ≤ (loads.map freight).sum + 2*out.next.serial + 4*out.size ∧
      a.full ≤ out.size + (if true then (loads.map Census.retained).sum else 0) ∧
      a.full ≤ out.size + (10*width + 10*out.next.serial + 130*U.card + 100*hs.length) ∧
      Test (lead true A S c μ p L hs stamp) (taken out) out.winner.isSome (markTime a n) ∧
      n ≤ serialBudget quota := by
  obtain ⟨_,q,ms,e,r⟩ := trigger z
  obtain ⟨loads,a,n,t,u,k,l,i,v₁,v₂⟩ := laden g f h v (initial_boundary f)
  have y : out.next.log = ms := e
  rw [y] at k v₁
  have w := mount_test (all_marked q) (mount_test r k)
  refine ⟨_,_,n,t,u,w,?_,?_,?_,?_,?_,v₂⟩
  · simpa only [markedBill,sourceBill,Bill.join,empty_union] using l.known
  · have m := l.ticks
    simp only [markedBill,sourceBill,Bill.join,taken_length]
    omega
  · simpa only [markedBill,sourceBill,Bill.join,taken_length,Nat.zero_add] using
      Nat.add_le_add_left l.full out.size

  · simpa only [markedBill,sourceBill,Bill.join,taken_length,Nat.zero_add] using
    Nat.add_le_add_left i out.size
  rw [←markTime_join,←markTime_join]
  exact mount_test (all_marked q) (mount_test r v₁)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

