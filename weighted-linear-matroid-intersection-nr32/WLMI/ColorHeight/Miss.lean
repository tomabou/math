import WLMI.ColorHeight.Count
import WLMI.Tensors.ColorSweep

/-! # The miss probability is small for every slot assignment

The inverse is the totalized inverse, so this also treats zero colors and
the zero count obtained by a wrong slot assignment.
-/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Design Weave
variable {N k : ℕ} {X : Ty}

def missExpr (a : Expr X .nat) : Expr X .real :=
  .seq (.pair (.seq (.pair (tally a) (.atom .unit)) (.atom .minus))
    (.seq (tally a) (.atom .recip))) (.atom .times)

theorem out_miss (h : 0 < N) (ι : Design.Name → Fin k) (x : V) (a : Expr X .nat) :
    out (raw h ι (missExpr a)) x =
      .real (((out (raw h ι (tally a)) x).weight - 1) *
        (out (raw h ι (tally a)) x).weight⁻¹) := by
  unfold missExpr
  rw [out_op,raw_pair,out_pair,out_op,out_op,raw_pair,out_pair]
  rfl

theorem miss_height {r : ℝ} (hr : RealAt 1 N r) : RealHeight ((r-1)*r⁻¹) (budget N) := by
  obtain ⟨x,hx,gx⟩ := integral (hr.sub (RealAt.one (Nat.two_pow_pos _)))
  obtain ⟨y,hy,gy⟩ := (integral hr).inv
  exact ⟨x*y,by rw [hx,hy,Rat.cast_mul],(gx.mul gy).mono (by unfold budget; omega)⟩

theorem Multiplier.miss {a : Expr X .nat} (ha : Certified a) : Multiplier (missExpr a) := by
  have g := Multiplier.tally ha
  refine ⟨?_,?_⟩
  · unfold missExpr
    exact Certified.mul (Certified.seq (g.checked.pair (.atom trivial)) (.atom trivial)) g.inv
  · intro N k h ι x
    rw [out_miss]
    exact miss_height (tally_integral h ι x a)

theorem miss_on (a : Expr X .nat) (p : Design.Stage) (x : X.atStage p) :
    (missExpr a).on p x = Spectrum.miss (min p.N (a.on p x)) := by
  change ((tally a).on p x - 1) * ((tally a).on p x)⁻¹ = _
  rw [tally_on,Spectrum.miss,div_eq_mul_inv]

end WLMI.ColorHeight
