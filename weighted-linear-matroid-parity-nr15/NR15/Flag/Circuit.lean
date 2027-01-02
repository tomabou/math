import NR15.Flag.Order

/-!
Flag-circuit §§3–4. The four-entry relation is used only on tests
annihilating a preceding or current span. It is enough to order the
nonzero comparisons. There is no requirement about intervening
opposite-colour output forms.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag
open Polynomial

/-- E is the set of tests, I the set of all arms. The coefficient ring
retains the names of side arms. The variable X records total degree. -/
structure Circuit (K E I : Type*) [CommRing K] where
  F : K[X]
  P : I → K[X]
  G : E → K[X]
  Q : E → I → K[X]
  nonzero : F ≠ 0

namespace Circuit
open NR15.Flag.Order

variable {K E I : Type*} [CommRing K] (C : Circuit K E I)

def result (e : E) (i : I) := C.F * C.Q e i - C.P i * C.G e
def value (e : E) (i : I) := (C.Q e i).coeff 0
def R := C.F.natTrailingDegree
def d (i : I) := C.R - (C.P i).natTrailingDegree

/-- A test in S attaining a nonzero value comes from persistence of the
marked representative after the comparison. -/
structure Good (i : I) (S : Set E) : Prop where
  vanish : ∀ e ∈ S, C.result e i = 0
  test : ∃ e ∈ S, C.value e i ≠ 0

variable {C} {i j k : I} {S T : Set E} {e : E} {a b : ℕ} [IsDomain K]

theorem Good.witness (v : C.Good i S) :
    C.P i ≠ 0 ∧ (C.P i).natTrailingDegree ≤ C.R ∧
    ∃ e ∈ S, C.value e i ≠ 0 ∧ C.G e ≠ 0 ∧ (C.G e).natTrailingDegree = C.d i := by
  obtain ⟨e,he,n⟩ := v.test
  obtain ⟨p,g,l⟩ := Order.split (sub_eq_zero.mp (v.vanish e he)) C.nonzero n
  unfold d R
  exact ⟨p,by omega,e,he,n,g,by omega⟩

theorem Good.low (v : C.Good i S) (he : e ∈ S) :
    Low (C.G e) (C.d i) :=
  bound (sub_eq_zero.mp (v.vanish _ he)) v.witness.1

theorem Good.mono (v : C.Good i S) (w : C.Good j T) (h : T ⊆ S) :
    C.d i ≤ C.d j := by
  obtain ⟨e,he,_,g,l⟩ := w.witness.2.2
  rw [← l]
  exact le_natTrailingDegree g (v.low (h he))

theorem Good.leading (v : C.Good i S) (he : e ∈ S) :
    C.F.trailingCoeff * C.value e i =
      (C.P i).trailingCoeff * (C.G e).coeff (C.d i) :=
  Order.leading (sub_eq_zero.mp (v.vanish _ he)) v.witness.2.1 v.witness.1

/-- Equality of the minimum degrees forces equality up to a nonzero
ratio. The identity is in the coefficient ring; no division is needed. -/
theorem Good.cross (v : C.Good i S) (w : C.Good j T)
    (h : T ⊆ S) (m : C.d i = C.d j) (he : e ∈ T) :
    (C.P j).trailingCoeff * C.value e i =
      (C.P i).trailingCoeff * C.value e j := by
  apply mul_left_cancel₀ (trailingCoeff_nonzero_iff_nonzero.mpr C.nonzero)
  rw [mul_left_comm C.F.trailingCoeff, v.leading (h he),m,
    mul_left_comm C.F.trailingCoeff, w.leading he,mul_left_comm]

def Proportional (T : Set E) (u v : E → K) :=
  ∃ e ∈ T, u e ≠ 0 ∧ v e ≠ 0 ∧ ∀ f ∈ T, u e * v f = u f * v e

theorem Good.same (v : C.Good i S) (w : C.Good j T)
    (h : T ⊆ S) (m : C.d i = C.d j)
    {x y : E → K} {u v' : K}
    (xi : ∀ e ∈ T, C.value e i = u * x e) (yj : ∀ e ∈ T, C.value e j = v' * y e) :
    Proportional T x y := by
  have rel (e : E) (he : e ∈ T) : (C.P j).trailingCoeff * u * x e =
      (C.P i).trailingCoeff * v' * y e := by
    rw [mul_assoc,mul_assoc,← xi e he,← yj e he]
    exact v.cross w h m he
  obtain ⟨e,he,e₀⟩ := w.test
  rw [yj e he] at e₀
  have z := rel _ he
  have a := mul_ne_zero (trailingCoeff_nonzero_iff_nonzero.mpr v.witness.1) e₀
  rw [← mul_assoc,← z] at a
  refine ⟨e,he,right_ne_zero_of_mul a,right_ne_zero_of_mul e₀,?_⟩
  intro f hf
  apply mul_left_cancel₀ (left_ne_zero_of_mul a)
  rw [← mul_assoc,← mul_assoc _ (x f),z,rel _ hf]
  ring

omit [IsDomain K] in
theorem Proportional.transfer {x y : E → K} (v : Proportional T x y) (sub : T ⊆ S)
    (lift : ∀ e ∈ S, ∃ f ∈ T, x e = x f ∧ y e = y f) :
    Proportional S x y := by
  obtain ⟨e,he,hx,hy,rel⟩ := v
  refine ⟨e,sub he,hx,hy,?_⟩
  intro f hf
  obtain ⟨g,hg,xg,yg⟩ := lift f hf
  rw [xg,yg]
  exact rel g hg

theorem Good.next (v : C.Good i S) (w : C.Good j T)
    (h : T ⊆ S) {x y : E → K} {u v' : K}
    (xi : ∀ e ∈ T, C.value e i = u * x e) (yj : ∀ e ∈ T, C.value e j = v' * y e)
    {B : Set E} (post : T ⊆ B)
    (lift : ∀ e ∈ B, ∃ f ∈ T, x e = x f ∧ y e = y f)
    (change : ¬ Proportional B x y) : C.d i < C.d j := by
  exact lt_of_le_of_ne (v.mono w h) fun m =>
    change ((v.same w h m xi yj).transfer post lift)

theorem Good.lower (v : C.Good i S) (he : e ∈ S) (k : I) :
    Low (C.result e k) (C.d i) := by
  have h : Low C.F (C.d i) := (start _).mono (Nat.sub_le _ _)
  exact (h.right _).sub ((v.low he).left _)

/-- The later test supplies a bound for *any* arm k already in the
span, including arms whose comparison coefficient was zero. -/
theorem Good.previous (v : C.Good i S) (zero : ∀ e ∈ S, C.result e k = 0) :
    Low (C.P k) (C.R - C.d i) := by
  obtain ⟨e,he,_,g,l⟩ := v.witness.2.2
  have eq := sub_eq_zero.mp (zero e he)
  rw [mul_comm (C.P k)] at eq
  rw [← l]
  exact bound eq g

theorem Good.upper (v : C.Good i S) (zero : ∀ e ∈ S, C.result e k = 0) (e : E) :
    Low (C.result e k) (C.R - C.d i) := by
  have h : Low C.F (C.R - C.d i) := (start _).mono (Nat.sub_le _ _)
  exact (h.right _).sub ((v.previous zero).right _)

end Circuit
end NR15.Flag
