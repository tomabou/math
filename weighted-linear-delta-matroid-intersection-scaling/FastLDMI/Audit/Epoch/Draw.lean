import FastLDMI.Audit.Epoch.PermitRun

/-! A producer run has the exact original clock. Its check witnesses
the annotation of every message and all individual poll/read permits. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {a : Signal I P} {b : Signal I Q} {z : Tag I} {ts : List (Tag I)}
    {f : Rule k a b} {d : MM.Result (Delivery I D P Q R)}

structure Draw (f : Rule k a b) (label : Receipt I K D Q) (batch cap : ℕ)
    (C : Finset I) (s : R) (z : Tag I) (xs : List P) (ts : List (Tag I))
    (d : MM.Result (Delivery I D P Q R)) (t : Tag I) (u v : List (Tag I)) : Prop where
  timed : d = pump k label batch cap C s xs
  guarded : ∃ j, Check f C batch cap C s z xs ts d.value.state t d.value.rest u d.value.sent v
    d.value.hard j ∧ Stored C j d.value.request ∧ d.value.cache = j.stock C
  queue : f.queue C d.value.cache d.value.state t
  rest : a.ready C d.value.rest u
  output : b.ready d.value.cache d.value.sent v

theorem draw (label : Receipt I K D Q) (batch cap : ℕ)
    (g : f.queue C C s z) (v : a.ready C xs ts) :
    ∃ t u l, Draw f label batch cap C s z xs ts (pump k label batch cap C s xs) t u l := by
  obtain ⟨_,_,_,_,_,j⟩ := burst_exists p batch cap C s xs
  obtain ⟨q,x,h,_⟩ := pump_spec k label j
  obtain ⟨t,u,l,r,d,m,o⟩ := check_ok f j Subset.rfl g v
  refine ⟨t,u,l,rfl,?_,?_,?_,?_⟩ <;> rw [h]
  · exact ⟨_,r,x,rfl⟩
  · exact d
  · exact m
  · exact o

theorem Draw.paid {t : Tag I} {u l : List (Tag I)}
    (r : Draw f recpt batch cap C s z xs ts d t u l) :
    C ∪ d.value.request.columns.toFinset = d.value.cache := by
  obtain ⟨_,_,h,e⟩ := r.guarded
  exact (Numeric.advance h).2.trans e.symm

theorem Draw.more {t : Tag I} {u l : List (Tag I)}
    (r : Draw f recpt batch cap C s z xs ts d t u l) :
    C ⊆ d.value.cache := by rw [←r.paid];exact subset_union_left

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
