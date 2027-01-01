import FastLDMI.Execution.Subcall.Live

/-! # Each attempt, including unsuccessful ones, records only charged steps -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Route

structure Funded (r : Route U V X) : Prop where
  read : Positive r.prepare
  search : Positive r.search

theorem Funded.paid {r : Route U V X} (h : Funded r) : Paid r.run := by
  rintro u x l ⟨v,_,_,e⟩
  rw [e]
  have p : Live (eval (Pulse.ref v)) := live_eval (by rw [Pulse.ref_time];decide)
  exact (((((live_eval (h.read u)).append (live_units _)).append p).append
    (live_units _)).append (live_eval (h.search v))).append (live_units _)

end Route

namespace Session

structure Funded (w : Session A U V X) : Prop where
  request : ∀ a, Positive (w.ask a)
  route : Route.Funded w.route
  receive : ∀ a, Positive (w.respond a)

theorem Funded.paid {w : Session A U V X} (h : Funded w) : Paid w.run := by
  rintro z y l ⟨p,r,d,_,e⟩
  rw [e]
  exact ((((live_eval (h.request _ _)).append (live_units _)).append
    (h.route.paid d)).append (live_units _)).append (live_eval (h.receive _ p))

end Session

namespace Trial

variable {w : Session A U V X} {d : Data (Fin n) I}
  {q : Cap} {x y : A} {l : Tape}

theorem round_live (h : Live l) (g : ℕ) : Live (round d q l g) :=
  ((((live_units _).append (live_number _)).append (live_units _)).append h).append
    (((live_units _).append (live_number _)).append (live_units _))

theorem Loop.live (h : Session.Funded w) (e : Loop w d x q y l) : Live l := by
  induction e with
  | done go => exact round_live (h.paid go) _
  | more go _ _ _ ih =>
    exact ((round_live (h.paid go) _).append ((live_number _).append (live_units _))).append ih

theorem paid (h : Session.Funded w) (d : Data (Fin n) I) : Paid (run w d) := by
  rintro x y l ⟨k,u,e⟩
  rw [e]
  exact ((live_units _).append (u.live h)).append (live_units _)

end Trial

end
end FastLDMI.Subcalls
