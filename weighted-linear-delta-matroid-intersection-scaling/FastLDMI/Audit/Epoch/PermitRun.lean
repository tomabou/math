import FastLDMI.Audit.Epoch.Start

/-! Local execution certified against a fixed table. In particular,
an outstanding charge in E does not authorize a read against C. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {a : Signal I P} {b : Signal I Q} {z : Tag I} {ts : List (Tag I)}

def annotate (f : Q → Tag I) (e : Pulse I Q) (ys : List (Tag I)) :=
  e.message.toList.map f ++ ys

inductive Check (f : Rule k a b) (C : Finset I) (batch : ℕ) :
    ℕ → Finset I → R → Tag I → List P → List (Tag I) →
    R → Tag I → List P → List (Tag I) → List Q → List (Tag I) → Bool → Spool.Bill I → Prop
  | stop {E s z xs u} : Check f C batch 0 E s z xs u s z xs u [] [] true .empty
  | idle {E s z n g} : Permit C E k s → p s = .need g →
      Check f C batch (n+1) E s z [] [] s z [] [] [] [] false .empty
  | take {E s z n g x i xs u r t rs v ys l hard j} :
      Permit C E k s → p s = .need g → a.valid C x i →
      Check f C batch n E (g x) i xs u r t rs v ys l hard j →
      Check f C batch (n+1) E s z (x::xs) (i::u) r t rs v ys l hard (Bill.tick.join j)
  | give {E s z n e y xs u r t rs v ys l hard j} :
      Permit C E k s → p s = .give e y →
      (∀ x, e.message = some x → b.valid (e.bill.stock E) x (f.send s z x)) →
      Check f C batch (n+1-e.bill.gas batch E) (e.bill.stock E) y (localTag I)
        xs u r t rs v ys l hard j →
      Check f C batch (n+1) E s z xs u r t rs v (e.message.toList ++ ys)
        (annotate (f.send s z) e l) hard (e.bill.join j)

variable {e' : Pulse I Q} {u : List Q} {tags : List (Tag I)}

omit [LinearOrder I] [Fintype I] in
theorem annotate_ready {g : Q → Tag I} (h : ∀ y, e'.message = some y → b.valid E y (g y))
    (l : E ⊆ F) (v : b.ready F u tags) :
    b.ready F (e'.message.toList ++ u) (annotate g e' tags) := by
  unfold annotate
  cases k₀ : e'.message with
  | none => exact v
  | some y => exact List.Forall₂.cons (b.grow l (h _ k₀)) v

omit [Fintype I] [Fintype X] in
theorem check_ok {r : R} {rs : List P} {ys : List Q} {hard : Bool} {j : Spool.Bill I}
    (f : Rule k a b) (m : Burst p batch n E s xs r rs ys hard j)
    (h : C ⊆ E) (q : f.queue C E s z) (v : a.ready C xs ts) :
    ∃ t l i, Check f C batch n E s z xs ts r t rs l ys i hard j ∧
      f.queue C (j.stock E) r t ∧ a.ready C rs l ∧ b.ready (j.stock E) ys i := by
  induction m generalizing z ts with
  | stop => exact ⟨_,_,_,.stop,by rw [Bill.stock_empty];exact q,v,.nil⟩
  | idle d =>
    cases v
    exact ⟨_,_,_,.idle (f.gate q) d,by rw [Bill.stock_empty];exact q,.nil,.nil⟩
  | take d _ ih =>
    cases v with
    | cons x r =>
      obtain ⟨_,_,_,k,p,l,t⟩ := ih h (f.take h q d x) r
      rw [Bill.stock_join,Bill.stock_tick]
      exact ⟨_,_,_,.take (f.gate q) d x k,p,l,t⟩
  | give d _ ih =>
    obtain ⟨g,e⟩ := f.give h q d
    obtain ⟨_,_,_,k,p,l,t⟩ := ih (h.trans (enlarged _ _)) g v
    rw [Bill.stock_join]
    exact ⟨_,_,_,.give (f.gate q) d e k,p,l,annotate_ready e subset_union_left t⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
