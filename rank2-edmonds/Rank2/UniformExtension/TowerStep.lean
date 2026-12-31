import Rank2.UniformExtension.Salt
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Quadratic steps over the prime field. In characteristic two,
u²+u = D and the next right-hand side is D u. Otherwise u² = D and
the next right-hand side is a+u on the first step, u thereafter. -/
set_option autoImplicit false
namespace Rank2.UniformExtension
open QuadraticAlgebra
variable {p k : ℕ} {F : Type} [Field F]

def linear (p : ℕ) (F : Type) [Field F] : F := if p = 2 then 1 else 0

def bias (s : Salt p) (k : ℕ) : ZMod p :=
  if p = 2 then 0 else if k = 0 then s.a else 0

abbrev Double (p : ℕ) (D : F) := QuadraticAlgebra F D (linear p F)

structure Good (s : Salt p) (k : ℕ) (D : F) [Algebra (ZMod p) F] : Prop where
  root : ∀ x : F, x^2 ≠ D + linear p F*x
  offset : p ≠ 2 → ¬IsSquare ((algebraMap (ZMod p) F (bias s k)) ^ 2 - D)

def successor [Algebra (ZMod p) F] (s : Salt p) (k : ℕ) (D : F) : Double p D :=
  ⟨algebraMap (ZMod p) F (bias s k), if p = 2 then D else 1⟩

theorem binary_base : ∀ x : ZMod 2, x^2 ≠ 1 + 1*x := by decide

theorem first_good [Fact p.Prime] {s : Salt p} (hs : s.Valid) : Good s 0 s.D := by
  rcases hs with ⟨rfl,hd⟩|⟨hp,hd,ha⟩
  · constructor
    · rw [hd]
      simp only [linear,ite_true]
      exact binary_base
    · exact fun hn => (hn rfl).elim
  constructor
  · intro x hx
    simp [linear,hp,pow_two] at hx
    exact hd ⟨x,hx.symm⟩
  intro _
  simpa [bias,hp] using ha

theorem even_lift {D : F} (h : ∀ x : F, x^2 ≠ D + 1*x)
    (hc : (2 : F) = 0) (z : QuadraticAlgebra F D 1) :
    z^2 ≠ (⟨0,D⟩ : QuadraticAlgebra F D 1) + 1*z := by
  intro hz
  apply h z.im
  have he := congrArg QuadraticAlgebra.im hz
  simp [pow_two] at he ⊢
  have h0 : z.re * z.im + z.im * z.re = 0 := by
    rw [mul_comm z.im,←two_mul,hc,zero_mul]
  linear_combination he - h0

theorem odd_lift {D b c : F} (hb : b = 0) (h : ¬IsSquare (c^2-D)) :
    ¬IsSquare (⟨c,1⟩ : QuadraticAlgebra F D b) := by
  subst b
  rintro ⟨x,hx⟩
  have ht := congrArg QuadraticAlgebra.norm hx
  rw [map_mul,norm_def] at ht
  apply h
  exact ⟨norm x,by simpa [pow_two] using ht⟩

theorem neg_square [Fintype F] (a b : F) [Fact (∀ x : F, x^2 ≠ a+b*x)] :
    IsSquare (-1 : QuadraticAlgebra F a b) := by
  let _ : Fintype (QuadraticAlgebra F a b) := Fintype.ofEquiv _ (equivProd a b).symm
  rw [FiniteField.isSquare_neg_one_iff,Fintype.card_congr (equivProd a b),Fintype.card_prod,
    Nat.mul_mod]
  have h : Fintype.card F % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases Fintype.card F % 4 <;> decide

variable [Algebra (ZMod p) F] {D : F} {s : Salt p}

theorem odd_successor (hp : p ≠ 2) (h : Good s k D) :
    ¬IsSquare (successor s k D) := by
  unfold successor Double
  simp only [linear,hp,ite_false]
  exact odd_lift (ite_eq_right hp) (h.offset hp)

theorem next_good [Fintype F] [hr : Fact (∀ x : F, x^2 ≠ D + linear p F * x)]
    (h : Good s k D) : Good s (k+1) (successor s k D) := by
  by_cases hp : p = 2
  · subst p
    constructor
    · have hc : (2 : F) = 0 := by
        simpa only [map_ofNat,map_zero] using congrArg (algebraMap (ZMod 2) F)
          (show (2 : ZMod 2) = 0 by decide)
      have ht := h.root
      simp only [linear,ite_true] at ht
      simp only [successor,bias,linear,ite_true,map_zero]
      exact even_lift ht hc
    · exact fun hn => (hn rfl).elim
  have he := odd_successor hp h
  constructor
  · intro x hx
    apply he
    exact ⟨x,by simpa only [linear, hp, ite_false, zero_mul,add_zero,pow_two] using hx.symm⟩
  · intro _
    have hm : IsSquare (-1 : Double p D) := neg_square D (linear p F)
    simp only [bias,hp,ite_false,Nat.succ_ne_zero,map_zero]
    exact fun hb => he (by simpa using hm.mul hb)

end Rank2.UniformExtension
