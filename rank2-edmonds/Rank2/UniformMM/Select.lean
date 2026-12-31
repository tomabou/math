import Rank2.UniformMM.Catalog
import Rank2.UniformMM.Request
import Rank2.Integral
import Mathlib.Data.Nat.Find

/-! Effective choice of the fixed tables. Only the requested rational
exponents influence this potentially very long initialization. -/
set_option autoImplicit false
namespace Rank2.UniformMM.Request
open OAI.LinearAlgebra.MatrixExponent

def Admissible (R : Request) : Prop :=
  Rectangle.U ((R.a:ℝ)/R.den) ((R.b:ℝ)/R.den) ((R.c:ℝ)/R.den) < (R.s:ℝ)/R.den

theorem exists_index (R : Request) (hp : R.Admissible) :
    ∃ v, R.accept (Catalog.entry v) = true := by
  unfold Admissible at hp
  obtain ⟨d,i,j,k,r,hd,hi,hj,hk,hr,hprice⟩ :=
    Integral.witness (by positivity) (by positivity) (by positivity) hp
  have hi' := (Rectangle.side_pos (show 0 < d by omega) _).trans_le hi
  have hj' := (Rectangle.side_pos (show 0 < d by omega) _).trans_le hj
  have hk' := (Rectangle.side_pos (show 0 < d by omega) _).trans_le hk
  have hu := Integral.Rank.areas (Int.castRingHom ℚ) hr hi' hj' hk'
  obtain ⟨x,y,z,hxyz⟩ := hr
  let F : MM.Formula i j k r := ⟨x,y,z,hxyz⟩
  refine ⟨Catalog.index d F,?_⟩
  rw [Catalog.entry_index, accept, decide_eq_true_eq]
  exact ⟨hd,hi',hj',hk',by dsimp [config]; omega,by dsimp [config]; omega,
    by dsimp [config]; rw [mul_comm]; omega,
    (side_iff _ _ _ _ R.pos).mp hi, (side_iff _ _ _ _ R.pos).mp hj,
    (side_iff _ _ _ _ R.pos).mp hk, (price_iff _ _ _ _ R.pos).mp hprice,check_freeze F⟩

/-- Try the integer certificates in order. Termination is guaranteed by
    the numerical bound, independently of n and the matrix entries. -/
def select (R : Request) (h : R.Admissible) : Config :=
  Catalog.entry (Nat.find (R.exists_index h))

theorem select_ok (R : Request) (h : R.Admissible) :
    R.Sufficient (R.select h) :=
  sound (Nat.find_spec (R.exists_index h))

end Rank2.UniformMM.Request
