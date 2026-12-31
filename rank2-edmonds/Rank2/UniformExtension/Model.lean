import Rank2.UniformExtension.Regular

/-! A finite-field model exists for the values computed by symbol.
This object is proof-only; the executable generator in Tables does
not build a field instance, choose a basis or find roots. -/
set_option autoImplicit false
namespace Rank2.UniformExtension
open Module

variable {p k : ℕ} {s : Salt p}

structure Model (s : Salt p) (k : ℕ) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [algebra : Algebra (ZMod p) F]
  b : Basis (Fin (degree k)) (ZMod p) F
  D : F
  good : Good s k D
  decode : ℕ → F
  coeff (x : ℕ) : (symbol s k x).val.label = regular b (decode x)
  next (x : ℕ) : (symbol s k x).val.next = regular b D
  uniq : ∀ {x y : ℕ}, (symbol s k x).val.rest = (symbol s k y).val.rest →
    decode x = decode y → x = y

theorem base_model [Fact p.Prime] (hs : s.Valid) : Nonempty (Model s 0) := by
  let b := Basis.singleton (Fin 1) (ZMod p)
  refine ⟨⟨ZMod p, b, s.D,first_good hs,
    fun x => ((x%2 : ℕ) : ZMod p),?_,?_,?_⟩⟩
  · intro x
    exact scalar_val b _
  · intro x
    exact scalar_val b _
  intro x y he hx
  change x/2 = y/2 at he
  have hp := (Fact.out : p.Prime).two_le
  have hm := congrArg ZMod.val hx
  rw [ZMod.val_natCast_of_lt (show x%2 < p by omega),
    ZMod.val_natCast_of_lt (show y%2 < p by omega)] at hm
  omega

theorem step_model (w : Model s k) : Nonempty (Model s (k+1)) := by
  let _ := w.field
  let _ := w.finite
  let _ := w.algebra
  let _ : Fact (∀ x : w.F, x^2 ≠ w.D + linear p w.F*x) := ⟨w.good.root⟩
  let _ : Fintype (Double p w.D) := Fintype.ofEquiv _
    (QuadraticAlgebra.equivProd w.D (linear p w.F)).symm
  let code := fun x => (⟨w.decode x,w.decode (symbol s k x).val.rest⟩ : Double p w.D)
  refine ⟨⟨Double p w.D,nextBasis w.b w.D,successor s k w.D,next_good w.good,code,
    ?_,?_,?_⟩⟩
  · intro x
    simp only [symbol,w.coeff,w.next]
    exact doubled_correct ..
  · intro x
    simp only [symbol,w.next]
    exact advance_correct ..
  intro x y he hx
  exact w.uniq (w.uniq he (congrArg QuadraticAlgebra.im hx))
    (congrArg QuadraticAlgebra.re hx)

theorem has_model [Fact p.Prime] (hs : s.Valid) (k : ℕ) : Nonempty (Model s k) := by
  induction k with
  | zero => exact base_model hs
  | succ k ih =>
    obtain ⟨w⟩ := ih
    exact step_model w

theorem Model.distinct (w : Model s k) (d : ℕ) (hd : d ≤ 2^degree k) :
    Function.Injective (fun i : Fin d => w.decode i.val) := by
  intro i j he
  apply Fin.ext
  apply w.uniq _ he
  rw [rest_eq,rest_eq,Nat.div_eq_of_lt (i.isLt.trans_le hd),Nat.div_eq_of_lt (j.isLt.trans_le hd)]

end Rank2.UniformExtension
