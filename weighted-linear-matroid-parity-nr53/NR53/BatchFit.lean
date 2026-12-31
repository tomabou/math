import NR53.BandJoin
import NR53.FifthRoot

/-! Geometric conditions shared by the fifth-root and square-root batching rules. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary.Route
open Finset Len NR53.Ladder.Bands
variable {F : Type} [Field F] [DecidableEq F] {x : Input F} {a : State F}
  {d r b L j u q t : ℕ} {v : Answer} {y : Fragment} {z : Cursor} {p : Builder F}
  {δ : ℝ} {I : Type*} {T : I → ℝ}

structure BatchFit (a : State F) (d b : ℕ) : Prop where
  room : Room a d b
  short : (d/2+1)^2 ≤ a.1.rows
  three : d = 3 → 2 ≤ b

theorem BatchFit.sq (i : BatchFit a d b) : b^2 ≤ a.1.rows := by
  rw [pow_two]
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans i.room.fit

theorem BatchFit.tall (i : BatchFit a d b) (h : Valid a) (l : 0 < a.1.rows)
    (e : Floor a d) (g : Hit a d) (n : d ≠ 1) (k : d ≠ 3) : Tall a d := by
  obtain ⟨V,U,w,t⟩ := g
  have := (w.length h).1
  exact ⟨h,l,e,⟨V,U,w,t⟩,by omega,by omega,i.short⟩

end NR53.Ordinary.Route
