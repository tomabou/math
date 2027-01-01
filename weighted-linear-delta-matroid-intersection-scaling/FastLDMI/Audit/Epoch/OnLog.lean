import FastLDMI.Audit.Epoch.Select

/-! The successful prefix is replayed without further column service.
Its invoices are already contained in the last trial's table. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {a : Signal I P} {b : Signal I Q} {z : Tag I} {ts : List (Tag I)}
    {ys : List Q} {win : Bool} {j : Spool.Bill I} {last : Option R}
    {events : List (StageEvent I P Q R)}

inductive OnLog (f : Rule k a b) (C : Finset I) :
    R → Tag I → List P → List (Tag I) → List Q → List (Tag I) →
    List (StageEvent I P Q R) → Option R → Prop
  | wait {s z g} : Permit C C k s → p s = .need g →
      OnLog f C s z [] [] [] [] [] (some s)
  | take {s z g x i xs ts ys l events last} :
      Permit C C k s → p s = .need g → a.valid C x i →
      OnLog f C (g x) i xs ts ys l events last →
      OnLog f C s z (x::xs) (i::ts) ys l (.receive s x::events) last
  | give {s z e r xs ts ys l events last} :
      Permit C C k s → p s = .give e r →
      (∀ x, e.message = some x → b.valid C x (f.send s z x)) →
      OnLog f C r (localTag I) xs ts ys l events last →
      OnLog f C s z xs ts (e.message.toList ++ ys) (annotate (f.send s z) e l)
        (.send s e::events) last
  | hit {s z e r y} : Permit C C k s → p s = .give e r → e.message = some y →
      b.valid C y (f.send s z y) →
      OnLog f C s z [] [] [y] [f.send s z y] [.send s e] none

omit [Fintype I] in
theorem present {e : Pulse I Q} (h : e.bill.columns ⊆ C) : e.bill.stock C = C :=
  union_eq_left.mpr h

omit [Fintype I] [Fintype X] in
theorem covered_log (f : Rule k a b) (g : Log p s xs ys win j events last)
    (v : f.queue C C s z) (h : j.columns ⊆ C) (inputs : a.ready C xs ts) :
    ∃ l, OnLog f C s z xs ts ys l events last ∧ b.ready C ys l := by
  induction g generalizing z ts with
  | wait r =>
    cases inputs
    exact ⟨_,.wait (f.gate v) r,.nil⟩
  | receive r _ ih =>
    cases inputs with
    | cons x i =>
      obtain ⟨_,g,d⟩ := ih (f.take Subset.rfl v r x) (subset_union_right.trans h) i
      exact ⟨_,.take (f.gate v) r x g,d⟩
  | @send s e r xs ys win j events last u _ ih =>
    have h₀ := f.give Subset.rfl v u
    rw [present (e:=e) (subset_union_left.trans h)] at h₀
    obtain ⟨_,t,i⟩ := ih h₀.1 (subset_union_right.trans h) inputs
    exact ⟨_,.give (f.gate v) u h₀.2 t,annotate_ready h₀.2 Subset.rfl i⟩
  | hit u t =>
    cases inputs
    have l := f.give Subset.rfl v u
    rw [present h] at l
    exact ⟨_,.hit (f.gate v) u t (l.2 _ t),.cons (l.2 _ t) .nil⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
