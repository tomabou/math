import GMP.Time.Search.CheckpointPrice

/-!
# Simultaneous control of the state, endpoint tag, and price

The numerical state at the stopping cursor can be used before
projection, including when the successful scan ended early.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change GMP.Outer

variable {Z X Y : Type} {P : Plant Z X Y} {n m k j C b : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {A : Agenda P G s}

structure Observed (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k C b : ℕ) (r : Run Plant.Output) : Prop where
  input : r.1.1 = board G s
  state : ∃ f, r.1.2.1.Ready G s (Reverse.execute G.matrix s (2*m+n) k).1.state f
  rows : r.1.2.1.data.rows = (boot (board G s)).1.2.2.data.rows
  tag : match (Reverse.execute G.matrix s (2*m+n) k).1 with
    | .done _ => r.1.2.2.1 = false
    | .hit _ j x y => r.1.2.2 = (true,j,num x,num y)
  cost : ∀ ⦃d⦄, d ≤ 25+161*Tree.capacity n m → r.2+(d+1)+1 ≤ limit n m C b k

theorem Agenda.Funded.observed (h : A.Funded C) (size : Compact n m) (k : ℕ) :
    Observed G s k C A.budget (P.checkpoint (k,board G s)) := by
  let z := P.init (board G s)
  let u := P.visits.run (k,dimensions G.matrix s,z.1)
  obtain ⟨out,fee⟩ := P.checkpoint_spec G s k
  obtain ⟨same,work⟩ := measured P.legal A.paid A.independent h.ready h.start k
  have live : A.active u.1.1 := output_live (R := A.sim) k h.ready h.start
  obtain ⟨⟨f,state⟩,release,rows,price⟩ := h.release live
  change (P.checkpoint (k,board G s)).1 = P.output u.1 n m at out
  change observeRun A.sim u.1 = _ at same
  rw [Plant.output,release] at out
  refine ⟨?_,⟨f,?_⟩,?_,?_,fun _ d => size.cost (h.init_cost size) work price fee d⟩
  · rw [out]
  · rw [out,← same,observe_state]
    exact state
  · rw [out]
    exact rows
  rw [out,← same]
  cases flag : u.1.2.1 <;> simp [observeRun,Device.decode,observe,marked,endpoint,flag]

end GMP.Search.Schedule
