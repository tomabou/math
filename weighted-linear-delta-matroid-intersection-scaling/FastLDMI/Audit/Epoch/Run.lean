import FastLDMI.Audit.Epoch.Erase

/-! Induction on the fuel precisely follows `tour`. No prefix has to
be predicted. An issued request is fulfilled before the child is entered. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}


open Numeric
open MM (Result)
variable {V B : Type} {N : ℕ}
    {U : Service N V B K} {M : Table N K} {A : Table N K}
    {C E : Finset (Fin N)} {τ : Tower (Fin N) P R}
    {c : Script X K D W τ} {a : Signal (Fin N) P} {z : Tags τ}
    {net : Network A c a} {ts : List (Tag (Fin N))}

theorem synchronize (ok : U.Valid n) (val : U.value = A) (batch cap fuel : ℕ)
    (ready : Prepared C net s z) (haveTable : stores A M C)
    (input : a.ready C xs ts) :
    ∃ r y H, Synchronized A U batch cap net fuel s z xs ts C M r y H ∧
      Prepared r.value.cache net r.value.state y ∧ stores A H.value r.value.cache ∧
      C ⊆ r.value.cache := by
  induction fuel generalizing P R xs C M ts with
  | zero =>
    cases net with
    | endpt => exact ⟨_,_,_,.finish haveTable,ready,haveTable,Subset.rfl⟩
    | layer => exact ⟨_,_,_,.stop haveTable,ready,haveTable,Subset.rfl⟩
  | succ i ih =>
    cases net with
    | endpt => exact ⟨_,_,_,.finish haveTable,ready,haveTable,Subset.rfl⟩
    | @layer P Q R J p v w k a b child bound label e f sub =>
      obtain ⟨t,u,j,g⟩ := draw label batch cap ready.1 input
      let q := pump k label batch cap C s.1 xs
      have table := supply_before ok val haveTable g.paid
      have lower := ready.2.more g.more
      obtain ⟨m,y,H,u₀,v₀,h₀,l₀⟩ := ih lower table g.output
      have l := g.more.trans l₀
      have upstairs : Prepared m.value.cache
          (Network.layer (bound:=bound) (l:=label) e f sub)
          (q.value.state,m.value.state) (t,y) :=
        ⟨f.grow l l₀ g.queue,v₀⟩
      by_cases goal : (m.value.answer || !q.value.hard) = true
      · exact ⟨_,_,_,.exit haveTable g u₀ goal,upstairs,h₀,l⟩
      obtain ⟨_,_,_,u₁,v₁,h₁,l₁⟩ := ih upstairs h₀ (Signal.promote g.rest l)
      exact ⟨_,_,_,.again haveTable g u₀ goal u₁,v₁,h₁,l.trans l₁⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
