import GMP.Time.Search.Refines
import GMP.Time.Search.Compact

/-!
# Initial and final credits of the prefix program
-/

namespace GMP.Search.Schedule.Agenda.Funded

open GMP.Cost GMP.Graphic UMP.HI Ordered Ordered.Input Change GMP.Outer GMP.Time

variable {Z X Y : Type} {P : Plant Z X Y} {n m C : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {A : Agenda P G s} (h : A.Funded C) (size : Compact n m)

include h

theorem ready : A.before 0 (P.init (board G s)).1 := h.setup.2.1

theorem start : (P.init (board G s)).1.view G s = initial G.matrix s := by
  change ((P.seed.run (boot (board G s)).1).1.core).view G s = _
  rw [h.setup.1]
  exact (boot_spec A.independent).2.2.1.journal

include size

theorem init_cost :
    let z := P.init (board G s)
    z.2 + z.1.price G s A.reserve ≤ (C+23001)*m*width n := by
  have setup := h.setup.2.2
  have boot := size.boot_cost A.independent
  dsimp only at boot
  rw [Nat.mul_assoc 23000] at boot
  have base := size.product
  have pos := size.mpos
  simp only [Plant.init,Cost.bind,Station.price,h.setup.1]
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 23001]
  omega

theorem release_cost {q : Station Z} (active : A.active q) :
    (P.finish q).2 ≤ (C+1)*m*width n := by
  have bill := (h.release active).2.2.2
  have base := size.product
  have pos := size.mpos
  simp only [Plant.finish,Cost.bind,ret,Nat.add_mul,Nat.one_mul]
  omega

theorem export_paths : Calls.Engine.Release P.engine G s A.sim ((C : ℝ)+23001) where
  ok q active := by
    obtain ⟨⟨f,state⟩,same,_,_⟩ := h.release active
    have bill := Nat.cast_le (α := ℝ) |>.mpr (h.release_cost size active)
    push_cast at bill
    change (P.finish q).1.1 = board G s ∧
      (∃ V, Routes.Image (P.finish q).1.2 (q.view G s) V) ∧ _
    refine ⟨by simp only [Plant.finish,Cost.bind,same,ret],?_,?_⟩
    · simp only [Plant.finish,Cost.bind,same,ret]
      exact state.directory.group.image
    exact bill.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (Nat.cast_nonneg m)) (W_nonneg n))

def starts : Calls.Engine.Starts P.engine G s ((C : ℝ)+23001) where
  sim := A.sim
  credit := Station.price G s A.reserve
  daily := allowance A.budget
  paid := A.paid
  ready := h.ready
  start := h.start
  release := h.export_paths size
  init_cost := by
    have v := Nat.cast_le (α := ℝ) |>.mpr (h.init_cost size)
    push_cast at v
    exact v
  daily_cost := by
    unfold allowance
    push_cast
    have one := scale_ge_one size.npos (show 0 ≤ (1 : ℝ)/4 by norm_num)
    linarith only [one,h.daily]

end GMP.Search.Schedule.Agenda.Funded
