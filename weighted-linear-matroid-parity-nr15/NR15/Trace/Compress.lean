import NR15.Trace.Quotient

/-! Carry the quotient through the actual numerical loop. The
certification for the old digit and the coordinate identity are
proved for the same arrays and reindexings. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace NR15.Trace
open NR53 NR53.Phase
variable {F : Type} [Field F] [DecidableEq F]
    {x : NR53.Bundle F} {L : Mat F x.r x.p} {J : Selection x.p} {w : Fin x.p → ℤ}

theorem Exact.clean (u : Exact L x.a) (a : Sheet L w J x.a x.d) :
    Exact L x.sweep.a := by
  obtain ⟨f,g,q,b,c⟩ := x.labels a.neat (a.neat.located a.weak)
  change Exact L x.collect.a
  rw [x.matrix_spec q b c]
  exact u.sweep q

theorem Exact.step (u : Exact L x.a) (a : Compact L w J x.a x.d) (pos : 0 < x.r) :
    Exact L (x.put x.step).a := by
  by_cases wide : 5*x.r < 2*x.h
  · rw [show x.step = x.moved.sweep.slot by simp [NR53.Bundle.step,wide]]
    exact Exact.clean (x:=x.moved) u (x.moved_sheet a pos wide)
  rw [show x.step = x.slot by simp [NR53.Bundle.step,wide]]
  exact u

theorem Exact.trail (u : Exact L x.a) (a : Compact L w J x.a x.d) (pos : 0 < x.r)
    (n : ℕ) : Exact L (x.atTime n).a := by
  induction n with
  | zero => exact u
  | succ n ih => exact Exact.step (x:=x.atTime n) ih (x.trail_spec a pos n).2.2.1 pos

theorem Exact.trim (u : Exact L x.a) (a : Compact L w J x.a x.d) (pos : 0 < x.r) :
    Exact L x.trim.a := by
  unfold NR53.Bundle.trim
  exact Exact.trail (x:=x) u a pos x.rounds

theorem Exact.pack (u : Exact L x.a) (a : Sheet L w J x.a x.d) (pos : 0 < x.r) :
    Exact L x.compress.a := by
  unfold NR53.Bundle.compress
  obtain ⟨_,c⟩ := x.sweep_spec a
  exact Exact.trim (x:=x.sweep) (L:=L) (w:=w) (J:=J) (Exact.clean (x:=x) u a) c pos

theorem Exact.next {t : Digit.Stage F} {y : Digit.Output F}
    (u : Exact t.x.matrix (Digit.sheet t y).a) (s : Digit.Exact t y) :
    Exact t.x.matrix (physical t.x (Digit.done t y)) :=
  Exact.pack (x:=Digit.sheet t y) (L:=t.x.matrix) (J:=t.x.decode y.1)
    (w:=markedCost t.x.weight (t.x.decode y.2.1)) u s t.pos

end NR15.Trace
