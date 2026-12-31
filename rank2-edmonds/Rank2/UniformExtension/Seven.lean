import Rank2.UniformMM.Check
import Rank2.UniformElim.Speed

/-! A concrete table for the tiny products in the extension emulation.
This avoids any search for a fast tensor. One constant-size check uses
integer arithmetic in the kernel; no approximation or native decision. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

open UniformMM

private def four (a b c d : ℤ) : Vector (Vector ℤ 2) 2 :=
  #v[#v[a,b],#v[c,d]]

/-- Strassen's seven products, row then column. -/
def seven : Rules 2 2 2 7 :=
  ⟨#v[four 1 0 0 1, four 0 0 1 1, four 1 0 0 0, four 0 0 0 1,
       four 1 1 0 0, four (-1) 0 1 0, four 0 1 0 (-1)],
   #v[four 1 0 0 1, four 1 0 0 0, four 0 1 0 (-1), four (-1) 0 1 0,
       four 0 0 0 1, four 1 1 0 0, four 0 0 1 1],
   #v[four 1 0 0 1, four 0 0 1 (-1), four 0 1 0 1, four 1 0 1 0,
       four (-1) 1 0 0, four 0 0 0 1, four 1 0 0 0]⟩

set_option maxHeartbeats 500000 in
theorem seven_valid : check seven := by decide +kernel

def blocks : Config := ⟨2,2,2,2,7,seven⟩

theorem blocks_speed : ∃ C : ℕ, 0 < C ∧ Solves blocks C 1 1 1 3 := by
  have h : MM.side 2 1 ≤ 2 := by simp [MM.side]
  have hp := fixed_formula (s:=3) (formula seven seven_valid)
    (by norm_num) (by norm_num) (by norm_num) le_rfl h h h
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by norm_num)
  simpa only [blocks,config,freeze_formula] using hp

end Rank2.UniformExtension
