import FastLDMI.Star.Differential
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Partial variations on rational functions

The quotient rule is proved directly from cross multiplication and
the product rule on the integral domain. It works in any characteristic.
-/

namespace FastLDMI.Star
noncomputable section
namespace Fraction
variable {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {D : R → R} {x y u v : F}

structure Rule {R : Type} [CommRing R] (D : R → R) : Prop where
  add : ∀ a b, D (a+b) = D a + D b
  prod : ∀ a b, D (a*b) = D a * b + a * D b
  zero : D 0 = 0
  one : D 1 = 0

local notation "ι" => algebraMap R F

def Graph (D : R → R) (x u : F) :=
  ∃ a b : R, ι b ≠ 0 ∧ x * ι b = ι a ∧ u * ι b + x * ι (D b) = ι (D a)

omit [IsFractionRing R F] [IsDomain R] in
theorem const (r : Rule D) (a : R) : Graph D (ι a) (ι (D a)) :=
  ⟨a,1,by simp,by simp,by simp [r.one]⟩

theorem inhabited (D : R → R) (x : F) : ∃ u, Graph D x u := by
  obtain ⟨a,b,h,rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have nz : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors h
  refine ⟨(ι (D a) - ι a / ι b * ι (D b))/ι b,a,b,nz,div_mul_cancel₀ _ nz,?_⟩
  rw [div_mul_cancel₀ _ nz,sub_add_cancel]

omit [IsDomain R] in
theorem unique (r : Rule D) (g : Graph D x u) (h : Graph D x v) : u = v := by
  obtain ⟨a,b,nb,e,f⟩ := g
  obtain ⟨c,k,nk,j,l⟩ := h
  have p : a*k = c*b := by
    apply IsFractionRing.injective R F
    rw [map_mul,map_mul,← e,← j]
    ring
  have q := congrArg (fun w => ι (D w)) p
  dsimp only at q
  rw [r.prod,r.prod,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
    ← f,← l,← e,← j] at q
  apply mul_right_cancel₀ (mul_ne_zero nb nk)
  linear_combination q

omit [IsFractionRing R F] [IsDomain R] in
theorem add (r : Rule D) (g : Graph D x u) (h : Graph D y v) :
    Graph D (x+y) (u+v) := by
  obtain ⟨a,b,nb,e,f⟩ := g
  obtain ⟨c,k,nk,j,l⟩ := h
  refine ⟨a*k + c*b,b*k,by rw [map_mul]; exact mul_ne_zero nb nk,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← e,← j]; ring
  · simp only [r.add,r.prod,map_add,map_mul,← f,← l,← e,← j]
    ring

omit [IsFractionRing R F] [IsDomain R] in
theorem mul (r : Rule D) (g : Graph D x u) (h : Graph D y v) :
    Graph D (x*y) (u*y + x*v) := by
  obtain ⟨a,b,nb,e,f⟩ := g
  obtain ⟨c,k,nk,j,l⟩ := h
  refine ⟨a*c,b*k,by rw [map_mul]; exact mul_ne_zero nb nk,?_,?_⟩
  · rw [map_mul,map_mul,← e,← j]; ring
  · simp only [r.prod,map_add,map_mul,← f,← l,← e,← j]
    ring


theorem extension (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] (r : Rule D) :
    ∃ d : Differential F, ∀ a, d.d (algebraMap R F a) = algebraMap R F (D a) := by
  choose f hf using inhabited D (F := F)
  let δ : Differential F :=
    ⟨⟨⟨f,unique r (hf 0) (by simpa [r.zero] using const (F := F) r 0)⟩,
      fun a b => unique r (hf _) (add r (hf a) (hf b))⟩,
      fun a b => unique r (hf _) (mul r (hf a) (hf b))⟩
  exact ⟨δ,fun a => unique r (hf _) (const r a)⟩

end Fraction

namespace Generic

variable {V K : Type} [Field K]
abbrev Poly (V K : Type) [Field K] := MvPolynomial V K
abbrev Fn (V K : Type) [Field K] := FractionRing (Poly V K)
def embed (V K : Type) [Field K] : Poly V K →+* Fn V K := algebraMap _ _
def incl (V K : Type) [Field K] : K →+* Fn V K := (embed V K).comp MvPolynomial.C
def X (K : Type) [Field K] (i : V) : Fn V K := embed V K (MvPolynomial.X i)

theorem dp (i : V) :
    Fraction.Rule (fun p : Poly V K => MvPolynomial.pderiv i p) := by
  exact ⟨fun a b => map_add _ _ _,fun _ _ => MvPolynomial.pderiv_mul,
    map_zero _,MvPolynomial.pderiv_one⟩

def diff (i : V) : Differential (Fn V K) :=
  Classical.choose (Fraction.extension (Fn V K) (dp (K := K) i))

theorem diff_map (i : V) (a : Poly V K) :
    (diff i).d (embed V K a) = embed V K (MvPolynomial.pderiv i a) :=
  Classical.choose_spec (Fraction.extension (Fn V K) (dp (K := K) i)) a

@[simp] theorem diff_const (i : V) (a : K) : (diff i).d (incl V K a) = 0 := by
  rw [incl,RingHom.comp_apply,diff_map,MvPolynomial.pderiv_C,map_zero]

theorem diff_X [DecidableEq V] (i j : V) :
    (diff i).d (X K j) = if j = i then 1 else 0 := by
  rw [X,diff_map]
  by_cases e : j = i
  · simp [e]
  · rw [MvPolynomial.pderiv_X_of_ne e,map_zero,if_neg e]

end Generic
end
end FastLDMI.Star
