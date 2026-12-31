import Rank2.Internal.Moves

/-! The generic interaction polynomial vanishes precisely for the
pairs that remain absent at every regular point over every extension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil Transfer
variable {K L : Type} [Field K] [Field L] {m : ℕ}
  {b : Right m K} {C S : Mid m K} {s : Support m} {t : Fin m → K} {i j : Fin m}

theorem fixedZero_iff_poly :
    FixedZero C b s i j ↔ wedgePoly C b s t i j = 0 := by
  constructor
  · intro h
    let g := algebraMap (Pol m K) (FunctionField m K)
    have hX := scale_variableAt s t
    rw [← scales_disp] at hX
    have hf : g.comp MvPolynomial.C = liftHom m K := rfl
    have hr := of_regular (disp_regular C s t)
    apply IsFractionRing.injective (Pol m K) (FunctionField m K)
    rw [wedgePoly_map hf hX hr, h _ _ _ (disp_supported _ _) _ hr,mul_zero,map_zero]
  · intro h L _ f x hx T hr
    let g : Pol m K →+* L := MvPolynomial.eval₂Hom f (fun i => x i + f (t i))
    have hf : g.comp MvPolynomial.C = f := by ext a; simp [g]
    have hX : (scale (variableAt s t)).map g = scales x := by
      rw [scale_map,scale_field]
      congr 1
      funext u
      unfold Supported at hx
      cases hu : s u <;> simp [variableAt,g,hu,hx]
    have hd : g (den C s t) ≠ 0 := by
      rw [den_map C hf hX,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
      exact hr.regular
    have he := wedgePoly_map (b := b) (i := i) (j := j) hf hX hr
    rw [h,map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hd)

theorem FixedZero.atPoint (h : FixedZero C b s i j) {x : Fin m → K} (hx : Supported s x)
    (hr : Resolves C (scales x) S) :
    wedge (advance C S) (moveR C S b) i j = 0 :=
  h _ (RingHom.id K) x hx S hr

theorem advance_compose (C S W : Mid m K) :
    advance (advance C S) W = advance C (S + (W + S*C*W + W*C*S + S*C*W*C*S)) := by
  simp only [advance,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

theorem moveR_compose (C S W : Mid m K) (b : Right m K) :
    moveR (advance C S) W (moveR C S b) =
      moveR C (S + (W + S*C*W + W*C*S + S*C*W*C*S)) b := by
  simp only [advance,moveR,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

theorem FixedZero.shift (h : FixedZero C b s i j) {x : Fin m → K} (hx : Supported s x)
    (hr : Resolves C (scales x) S) :
    FixedZero (advance C S) (moveR C S b) s i j := by
  intro L _ f y hy W hw
  have he := resolves_map hr f
  rw [scales_map] at he
  rw [advance_map] at hw
  have hr' := he.compose hw
  rw [← scales_add] at hr'
  rw [advance_map,moveR_map,advance_compose,moveR_compose]
  exact h _ _ _ ((hx.map f).add hy) _ hr'

end Rank2.Internal
