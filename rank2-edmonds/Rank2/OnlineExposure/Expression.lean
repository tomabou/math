import Rank2.Auto.Polynomial
import Rank2.OnlineExposure.Numeric

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner Audit Expose.Polys 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program

/-- Zero and unit are the only literals. An integer leaf uses the
same charged additions or subtractions as the algebraic source term. -/
def positive : ∀ n : ℕ, EP (constant A (.ofNat n))
  | 0 => EP.fixed (EC.lit false)
  | n+1 => EP.add (positive n) (EP.fixed (EC.lit true))

def negative : ∀ n : ℕ, EP (constant A (.negSucc n))
  | 0 => EP.sub (EP.fixed (EC.lit false)) (EP.fixed (EC.lit true))
  | n+1 => EP.sub (negative n) (EP.fixed (EC.lit true))

def integer : ∀ z : ℤ, EP (constant A z)
  | .ofNat n => positive n
  | .negSucc n => negative n

def symbols (k : Fin 6) : ∀ z : Axis.Variables 6, EP (Axis.symbols k z)
  | .inl i => by
    rw [Axis.symbols]
    by_cases h : i = k
    · rw [ite_eq_left h];exact EP.variableX
    rw [ite_eq_right h]
    exact EP.fixed (a:=8) (by emit_ec)
  | .inr (p,q) => by
    rw [Axis.symbols]
    exact EP.fixed (a:=8) (by emit_ec)

abbrev Term := Recipe (Axis.Variables 6)

def expression (k : Fin 6) : ∀ z : Term, EP (z.build (Axis.symbols k))
  | .int a => integer a
  | .add p q => EP.add (expression k p) (expression k q)
  | .times p i => EP.mul (expression k p) (symbols k i)

noncomputable def recipeFor (s : Slot 6) : Term :=
  expansion (Slot.test (Axis.left 6) (Axis.mid 6) (Axis.right 6) (Axis.point 6) s)

def coefficients (D : ℕ) (hD : D = Device.degree) (l : Fin 6) (s : Slot 6)
    (r : Term) (hr : r = recipeFor s) :
    EC (Axis.coefficients l s) permit 8 := by
  change EC (((recipeFor s).build (Axis.symbols l)).vector (Device.degree+1)) permit 8
  rw [←hr,←hD]
  exact (expression l r).vector (D+1) (by decide)


end Program

end Rank2.OnlineExposure
