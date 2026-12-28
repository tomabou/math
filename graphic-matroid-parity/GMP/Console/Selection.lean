import GMP.Console.Choice

/-!
# Agreement with the virtual channel at every date

The rule reads the step of a maximal shell only for rows on its
mouth.  Other rows impose no constraint on the step.  This argument
works for either choice of the closing policy.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input
open GMP.Cost GMP.Queries GMP.Queries.Tracks GMP.Panels.Commit
open scoped Classical

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a} {ε : Bool}
  {W : Type} {get : Shelf.Get W} {q : Delta.Room W} {u : Commit.Ledger}
  {r w r₃ : Row n m} {D : Front (Row n m)} {sel : ℕ} {ban : Classes.Ban}

attribute [local irreducible] pack

variable (B : h.Bag)

theorem ledger_slip_of (v : B.LedgerOK ε u) (l : B.sense ε r)
    (pos : 0 < h.rank r) :
    Console.slip ((h.pack.1.1,u),r.val) = B.slipAt r := by
  change Bands.slip (h.upTag r,(Commit.terminal u (h.crest r)).1) = _
  apply B.slipAt_upper l pos
  intro J mouth
  rw [(h.crest_iff (B.known l)).mpr mouth,v.count]

theorem ledger_sheet (st : Delta.State B ε get c q) :
    ∃ v, Console.sheet q = (h.pack.1.1,v) ∧ B.LedgerOK ε v := by
  obtain ⟨U,L,z,d,v,_,_,record,_⟩ := st.1
  exact ⟨U,by rw [Console.sheet,v]; rfl,record⟩

theorem ledger_slip (st : Delta.State B ε get c q) (l : B.sense ε r)
    (pos : 0 < h.rank r) :
    Console.slip (Console.sheet q,r.val) = B.slipAt r := by
  obtain ⟨v,eq,full⟩ := B.ledger_sheet st
  rw [eq]
  exact B.ledger_slip_of full l pos

theorem ledger_pair (st : Delta.State B ε get c q)
    (l : B.sense ε r) (u : B.sense ε w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) :
    Console.pair (Console.sheet q,Dispatch.keys (B.view ε).virtual r w) =
      (B.slipAt r,B.slipAt w) :=
  Prod.ext (B.ledger_slip st l pos) (B.ledger_slip st u (pos.trans_eq same))

theorem ledger_route (st : Delta.State B ε get c q)
    (l : B.sense ε r) (u : B.sense ε w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) :
    Console.classify (Console.sheet q,Dispatch.keys (B.view ε).virtual r w) =
      B.verdict r w := by
  rw [Console.classify,B.ledger_pair st l u same pos,B.dispatch_bit l u same]

namespace Inquiry

variable {B} (msg : B.Inquiry ε D r w sel ban)
include msg

theorem ledger_selection (st : Delta.State B ε get c q) (hj : j < i) (b : Bool) :
    let a := B.inquiry ε r w sel ban
    Console.select (Console.sheet q,i,Posts.block a b*i+j,a) =
      B.channel r w sel b := by
  have id : Posts.block (B.inquiry ε r w sel ban) b = 2*(h.rank r-1)+b.toNat := rfl
  dsimp only [Console.select]
  rw [id,Cords.read_block b hj]
  rw [inquiry]
  dsimp only
  rw [B.ledger_pair st msg.first msg.second msg.same msg.high]
  rfl

theorem ledger_answer (st : Delta.State B ε get c q) (hj : j < 2*Tracks.span n)
    (b : Bool) (S : Plugs.Store) :
    let a := B.inquiry ε r w sel ban
    Console.ask ((Console.sheet q,listing h S),Posts.block a b*(2*Tracks.span n)+j,a) =
      B.dispatchAt S r w sel b := by
  have e := msg.ledger_selection st hj b
  dsimp only at e
  dsimp only [Console.ask,listing]
  rw [e]
  rfl

end Inquiry

end GMP.Panels.FrozenChart.Bag
