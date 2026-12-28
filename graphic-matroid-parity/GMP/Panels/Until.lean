import GMP.Panels.Meter

/-!
# Termination before the loop bound and exact success criterion
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors Dispatch

variable {S : Type} {n : ℕ} {D : Service S} {C : Catalog D.directory n}
  {B : Board (Fin n)} {u : Front (Fin n)} {s : Desk S} {a : Buffer}
  {x y i j : Fin n}

/-- The loop cannot exhaust its fuel unfinished. Every tick is charged
to a decrease of the rank or to a single terminal allowance. -/
theorem span_correct (svc : Supports D B C) (fit : Fits C u s)
    (acc : B.Accurate u) (ladder : Ladder B u a x y i j) (f fuel index : ℕ)
    (room : 2*u.mass + B.level i < fuel) :
    Done B C x y a.size (span D (B.level x) f (B.level i) s a fuel index)
      (meter C u s (B.level i) + rate C) := by
  induction fuel generalizing i j u s a index with
  | zero => omega
  | succ fuel ih =>
    by_cases src : B.level i = 0
    · rw [src,span_source]
      exact done_source fit acc ladder src f
    have pos := Nat.pos_of_ne_zero src
    have read := ladder.read
    obtain ⟨v,valid,verdict,cost⟩ := svc.attempt fit acc ladder.reach ladder.request pos
    generalize signal : (Dispatch.attempt D (s,B.level i,i.val,j.val)).1.2 = action at verdict
    cases verdict with
    | stuck bad =>
      by_cases top : B.level i = B.level x
      · have last := done_stop valid ladder bad cost top f
        rw [top] at read signal last ⊢
        rw [span_stop D _ _ _ _ _ _ (top ▸ pos) read signal]
        exact last
      obtain ⟨p,q,hp,prev⟩ := ladder.pop top bad
      have drop := bad.drop
      have rank : 2*v.mass + (B.level i + 1) < 2*u.mass + B.level i := by omega
      have enough : 2*v.mass + B.level p < fuel := by omega
      have tail := ih valid bad.accurate prev (index+1) enough
      rw [hp] at tail
      rw [span_back D _ _ _ _ _ _ _ pos read signal top]
      have paid := paid_step cost rank
      exact tail.add (by omega)
    | @descend p q req cross =>
      have hp := Board.row_level ladder.reach.level cross.left
      have next := ladder.push cross req
      have rank : 2*u.mass + (B.level i - 1) < 2*u.mass + B.level i := by omega
      have enough : 2*u.mass + B.level p < fuel := by omega
      have tail := ih valid acc next (index+1) enough
      rw [Array.size_setIfInBounds,show B.level p = B.level i - 1 by omega] at tail
      rw [span_go D _ _ _ _ _ _ _ pos read (p.val,q.val) signal]
      have paid := paid_step cost rank
      exact tail.add (by omega)

end GMP.Panels.Stack
