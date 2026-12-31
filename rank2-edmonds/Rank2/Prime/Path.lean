import Rank2.Prime.Ray

/-! The first coefficient of a moved interaction has three insertions. The second has six, in the order prescribed by the two inserted directions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil Matrix
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def linearTerm (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m)
    (D : Mid m K) : Matrix Unit Unit K :=
  a*D*C*(pin i : Mid m K)*C*(pin j : Mid m K)*b + a*(pin i : Mid m K)*C*D*C*(pin j : Mid m K)*b + a*(pin i : Mid m K)*C*(pin j : Mid m K)*C*D*b

def squareTerm (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m)
    (D E : Mid m K) : Matrix Unit Unit K :=
  a*D*C*E*C*(pin i : Mid m K)*C*(pin j : Mid m K)*b + a*D*C*(pin i : Mid m K)*C*E*C*(pin j : Mid m K)*b +
  a*D*C*(pin i : Mid m K)*C*(pin j : Mid m K)*C*E*b + a*(pin i : Mid m K)*C*D*C*E*C*(pin j : Mid m K)*b +
  a*(pin i : Mid m K)*C*D*C*(pin j : Mid m K)*C*E*b + a*(pin i : Mid m K)*C*(pin j : Mid m K)*C*D*C*E*b

theorem pin_map {L : Type} [Field L] (f : K →+* L) (i : Fin m) :
    (pin i).map f = pin i := by
  rw [pin_eq,pin_eq,scales_map]
  simp [Function.comp_def,apply_ite f]

theorem Taylor.trans_eq {z : Ext K} {a b c d e f : K} (h : Taylor z a b c)
    (ha : a=d) (hb : b=e) (hc : c=f) : Taylor z d e f := ha ▸ hb ▸ hc ▸ h

set_option maxHeartbeats 500000 in
theorem Ray.hit (hr : Ray C D S) (a : Left m K) (b : Right m K) (i j : Fin m) :
    Taylor (Internal.hit (lhs a C S) (mid C S) (rhs b C S) i j)
      (Internal.hit a C b i j) (linearTerm a C b i j D () ())
      (squareTerm a C b i j D D () ()) := by
  have hh := ((((hr.left a).mul_right (pin i)).mul hr.center).mul_right (pin j)).mul (hr.right b)
  rw [← pin_hit,←pin_hit]
  rw [pin_map,pin_map] at hh
  have ht := hh () ()
  refine ht.trans_eq rfl ?_ ?_
  · unfold linearTerm
    simp only [Matrix.add_mul,← Matrix.mul_assoc,Matrix.add_apply]
    abel
  · unfold squareTerm
    simp only [Matrix.add_mul,← Matrix.mul_assoc,Matrix.add_apply]
    abel

theorem linear_pin (a : Left m K) (C : Mid m K) (b : Right m K) (i j k : Fin m) :
    linearTerm a C b i j (pin k) () () =
      triple a C b k i j + triple a C b i k j + triple a C b i j k := by
  simp only [linearTerm,Matrix.add_apply,pin_triple]

theorem square_pin (a : Left m K) (C : Mid m K) (b : Right m K) (i j k l : Fin m) :
    squareTerm a C b i j (pin k) (pin l) () () =
      quadruple a C b k l i j + quadruple a C b k i l j + quadruple a C b k i j l +
      quadruple a C b i k l j + quadruple a C b i k j l + quadruple a C b i j k l := by
  simp only [squareTerm,Matrix.add_apply,pin_quadruple]

end Rank2.Prime
