import WLMI.SetupHeight.GaussFast
import WLMI.SetupHeight.TallReduce
import WLMI.SetupHeight.Composition

/-! # A closed polynomial for the tall reduction and its composition with a square solver -/
noncomputable section
namespace WLMI.GaussBits
open Height ProductBits
variable {r s u a d : ℕ}

def cost (F : MM.Family a a a (a+a+d)) :=
  Fixed.rate F.rule * (Fixed.size F.rule+1)

def factor (F : MM.Family a a a (a+a+d)) := 5000 + 5*cost F

theorem cap_le (hr : r ≤ 4*s) (hu : u ≤ 23*s^2) (hs : 0 < s) :
    cap r u ≤ 5000*s^4 := by
  change 3*(r*(u+0+r)+(r+r)*(r*(u+0+r)+0+(r+r))+r+1) ≤ _
  calc
    _ ≤ 3*(4*s*(23*s^2+0+4*s)+(4*s+4*s)*(4*s*(23*s^2+0+4*s)+0+(4*s+4*s))+4*s+1) := by
      gcongr
    _ ≤ _ := by
      have h₁ := Nat.le_self_pow (by decide : 4 ≠ 0) s
      have h₂ := Nat.pow_le_pow_right hs (by decide : 2 ≤ 4)
      have h₃ := Nat.pow_le_pow_right hs (by decide : 3 ≤ 4)
      ring_nf
      omega

theorem fee_le (F : MM.Family a a a (a+a+d)) (hr : r ≤ 4*s)
    (hu : u ≤ 5000*s^4) (hs : 0 < s) :
    Ordinary.fee F.rule r u ≤ factor F * s^4 := by
  unfold Ordinary.fee factor cost
  rw [add_mul 5000,mul_assoc (r+1),mul_right_comm 5]
  apply Nat.add_le_add hu
  have := Nat.le_self_pow (by decide : 4 ≠ 0) s
  exact Nat.mul_le_mul_right _ (by omega)

theorem price_le (F : MM.Family a a a (a+a+d)) (hr : r ≤ 2*s)
    (hu : u ≤ 23*s^2) (hs : 0 < s) :
    price F r u ≤ factor F * s^4 :=
  fee_le F (by omega) (cap_le (by omega) hu hs) hs

end WLMI.GaussBits

namespace WLMI.TallBits
open History WeightBits Twin WLMI.BodyHeight Height Tall ProductBits
variable {n r s m e : ℕ} (Q : MM.Square) (hn : 0 < n)

abbrev overhead := GaussBits.factor (a:=2) (d:=1) Q

theorem certified (hs : n ≤ s) : Sites Q hn s (overhead Q * s^4) := by
  have hs' : 0 < s := by omega
  constructor
  · intro X hx
    exact (GaussBits.fast (a:=2) (d:=1) Q (by decide) (by omega : 0 < n+n)
      le_rfl (by omega) hx).mono
      (GaussBits.price_le (a:=2) (d:=1) Q (by omega) le_rfl hs')
  · intro Y X hy _
    exact PivotBits.TraceCheck.OK.mono
      (Ordinary.square_one Q (by omega : 0 < n+n) (by omega) (by omega) le_rfl
        (A:=Y) (D:=X) (u:=248*s^3) (.inl hy))
      (GaussBits.fee_le (a:=2) (d:=1) Q (by omega)
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hs' (by decide))) hs')

variable (A B : Tab ℚ r n) (w : Fin n → ℚ)

/-- All nonlinear sites of both summaries and the reduction, including the
actual recursive generalized inverse and the fixed product formula. -/
theorem reduce_complete :
    charged (overhead Q * (inputBits A B w)^4) (reduction Q hn r) (inputValue (input A B w)) := by
  have hs : n ≤ inputBits A B w := by unfold inputBits; omega
  refine reduce_charged Q hn A B w ?_ (certified Q hn hs)
  have h₁ : 0 < overhead Q := by unfold overhead GaussBits.factor; omega
  exact hs.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ h₁).trans Nat.lt_two_pow_self.le))

/-- A square solver with a polynomial bound yields a tall solver, with
no remaining conditions on preprocessing or on the random input. -/
theorem surround_complete (hr : n ≤ r) (p : Uniform.Shape) (ξ : p.1.Space)
    (hsquare : ∀ (U V : Tab ℚ n n) (f : Fin n → ℚ),
      charged (m*(inputBits U V f)^e) p.2 (.prod (inputValue (input U V f)) (p.1.load ξ))) :
    charged ((overhead Q+m*24^e)*(inputBits A B w)^(4+3*e))
      (surround r Q hn p).2 (.prod (inputValue (input A B w)) ((surround r Q hn p).1.load ξ)) :=
  surround_charged Q hn A B w hr p ξ (reduce_complete Q hn A B w) hsquare

end WLMI.TallBits

namespace WLMI.Setup

theorem tall_bound (R : Epilogue.Resources) : TallBound R (TallBits.overhead R.q) 4 :=
  fun hn _ => TallBits.reduce_complete R.q hn

theorem tall_polynomial (R : Epilogue.Resources) : ∃ M e, TallBound R M e :=
  ⟨_,_,tall_bound R⟩

end WLMI.Setup
end
