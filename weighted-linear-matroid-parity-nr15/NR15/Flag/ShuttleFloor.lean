import NR15.Flag.ShuttlePaid
import NR15.Terrain.Range
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace NR15.Terrain
open NR53 NR15.Digit NR15.Stairs NR15.Tune
variable {F : Type} [Field F] [DecidableEq F]
  {n w d i j : ℕ} {t : Stage F} {a : Design}

theorem Floor.step (x : Floor a t w n d) (z : i ≤ a.d) :
    Lift.Step n (pitch a t w d) i := by
  let _ : NeZero n := ⟨by have := x.wide;omega⟩
  have q := x.limit (d:=d) i
  have h := depth_le (t:=t) (w:=w) (d:=d) z
  exact ⟨pitch_valid _ _ _ _,z,q,x.rows,x.room.2.2,
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 8192)).trans h,q.active,x.needed z⟩

theorem Floor.steps (x : Floor a t w n d) (s : i ≤ a.d+1) :
    ∀ j, j < i → Lift.Step n (pitch a t w d) j :=
  fun _ k => x.step (by omega)

end NR15.Terrain

