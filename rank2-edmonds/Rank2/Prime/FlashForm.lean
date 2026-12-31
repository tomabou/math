import Rank2.Prime.Expose
import Rank2.Prime.Atomic
import Rank2.Internal.SquareF

/-! Clearing two linear denominators per site gives degree at most seven for every directed defect. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Numeric.Flash
open SquareF
abbrev Data := Both (Star.TableW 3) (Both Scalar Scalar)
abbrev Atom := PowerF Data
abbrev Frame := SquareF.Form Data
variable {K : Type} [Field K] [DecidableEq K] {W : Cells 3 K} {t a b : K}

def data (W : Cells 3 K) (a b : K) : Data K := (W,a,b)
def base (i j : Fin 3) : Frame := fun p q =>
  .fixed (.get (.atIdx (.atIdx .fst i) j) p q)
def one : Atom := .fixed (.lit true)
def zero : Atom := .fixed (.lit false)
def A (i : Fin 3) : Atom := .add one (.mul .variableX (base 0 i 1 1))
def B (i : Fin 3) : Atom := .add one (.mul .variableX (base i 0 0 0))
def mix (i j : Fin 3) : Frame :=
  plus (base i j) (SquareF.scale .variableX (times (base i 0) (base 0 j)))

def F (i : Fin 3) : Frame := fun p q =>
  if q = 0 then
    if p = 0 then .mul (A i) (B i) else .mul (A i) (.mul .variableX (base i 0 1 0))
  else if p = 0 then zero else one

def G (i : Fin 3) : Frame := fun p q =>
  if p = 0 then
    if q = 0 then one else zero
  else if q = 0 then .mul (B i) (.mul .variableX (base 0 i 1 0)) else .mul (B i) (A i)

def numerator (i j : Fin 3) : Frame := times (times (G i) (mix i j)) (F j)
def weight (i j : Fin 3) : Atom := .mul (B i) (A j)

def cleared : Atom :=
  .sub (.sub (.mul (weight 2 1) (numerator 1 2 1 1)) (.mul (weight 1 2) (numerator 2 1 0 0)))
    (.mul (weight 2 2) (.sub (numerator 1 1 1 1) (numerator 1 1 0 0)))

def target : Atom := .mul .variableX (.add (.fixed (.seq .snd .fst))
  (.mul .variableX (.fixed (.seq .snd .snd))))

abbrev Test := Fin 5
def test (r : Test) : Atom :=
  ![A 1,B 1,numerator 1 2 1 0,cleared,target] r

theorem deg_base (i j : Fin 3) : Deg (base i j) 0 := fun _ _ => le_rfl

theorem deg_mix (i j : Fin 3) : Deg (mix i j) 1 :=
  (deg_base i j).plus (((deg_base i 0).times (deg_base 0 j)).scale (show
    (PowerF.variableX (A := Data)).bound ≤ 1 from le_rfl))

theorem deg_F (i : Fin 3) : Deg (F i) 2 := by
  intro p q
  fin_cases p <;> fin_cases q <;> first | exact le_rfl | exact Nat.zero_le _

theorem deg_G (i : Fin 3) : Deg (G i) 2 := by
  intro p q
  fin_cases p <;> fin_cases q <;> first | exact le_rfl | exact Nat.zero_le _

theorem deg_num (i j : Fin 3) : Deg (numerator i j) 5 :=
  ((deg_G i).times (deg_mix i j)).times (deg_F j)

theorem deg_cleared : cleared.bound ≤ 7 :=
  max_le (max_le (Nat.add_le_add (show (weight 2 1).bound ≤ 2 from le_rfl) (deg_num 1 2 1 1))
    (Nat.add_le_add (show (weight 1 2).bound ≤ 2 from le_rfl) (deg_num 2 1 0 0)))
    (Nat.add_le_add (show (weight 2 2).bound ≤ 2 from le_rfl)
      (max_le (deg_num 1 1 1 1) (deg_num 1 1 0 0)))

theorem deg_test (r : Test) : (test r).bound < 8 := by
  fin_cases r
  · exact Nat.lt_succ_of_le (show (A 1).bound ≤ 7 from by decide)
  · exact Nat.lt_succ_of_le (show (B 1).bound ≤ 7 from by decide)
  · exact Nat.lt_succ_of_le ((deg_num 1 2 1 0).trans (by decide))
  · exact Nat.lt_succ_of_le deg_cleared
  exact Nat.lt_succ_of_le (show target.bound ≤ 7 from by decide)

end Numeric.Flash

end Rank2.Prime
