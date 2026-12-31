import Rank2.Auto.Continuation

/-! Rebracketing a stored intermediate result preserves both projections
of an execution, so work at the end can pay for the whole composition. -/
set_option autoImplicit false
namespace Rank2.Online.EC
variable {A B C D : Wire} {c b : ℕ}

@[macro_inline] def rebracket {p : Code A B} {q : Code (Both A B) C} {r : Code C D}
    (e : EC ((p.keep q).seq r) c b) : EC (p.keep (q.seq r)) c b where
  run := e.run
  same := e.same
  ok := by
    intro K _ _ N h x y hx
    have hh : (p.keep (q.seq r)).run h y = ((p.keep q).seq r).run h y := by
      simp only [Code.run,Run.bind,Nat.add_assoc,max_assoc]
    rw [hh]
    exact e.ok h hx

end Rank2.Online.EC
