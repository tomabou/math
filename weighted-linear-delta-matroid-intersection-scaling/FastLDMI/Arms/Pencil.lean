import FastLDMI.Arms.Portal

/-! # A square-free sum with independent variables -/
open Matrix Finset LDMI MvPolynomial
open scoped Matrix
namespace FastLDMI.Arms

noncomputable section

variable {I R : Type} [CommRing R] (m : Finset I)

def pencil (a : R) (z : I → R) : MvPolynomial I R :=
  C a + ∑ i ∈ m, X i * C (z i)

theorem pencil_zero (a : R) (z : I → R) :
    pencil m a z = 0 ↔ a = 0 ∧ ∀ i ∈ m, z i = 0 := by
  classical
  constructor
  · intro e
    have q := congrArg (eval (fun _ => (0 : R))) e
    simp [pencil] at q
    refine ⟨q,fun i r => ?_⟩
    have v := congrArg (eval (fun j => if j = i then (1 : R) else 0)) e
    simpa [pencil,q,ite_mul,r] using v
  rintro ⟨rfl,v⟩
  rw [pencil,map_zero,zero_add]
  exact sum_eq_zero fun i r => by simp [v i r]

theorem pencil_diff (a b : R) (v w : I → R) :
    pencil m a v - pencil m b w = pencil m (a-b) (fun i => v i-w i) := by
  simp only [pencil,map_sub,mul_sub,sum_sub_distrib]
  ring

def flow (z : I → R) : MvPolynomial I R := ∑ i ∈ m, X i * C (z i)

theorem flow_one (a b : R) (v : I → R) :
    C a + flow m v * C b = pencil m a (fun i => v i*b) := by
  simp only [pencil,flow,sum_mul,map_mul,mul_assoc]

theorem flow_det (a b c d x y : R) (v w : I → R) :
    (C a + flow m v * C x) * (C d + flow m w * C y) -
      (C b + flow m v * C y) * (C c + flow m w * C x) =
    pencil m (a*d - b*c) (fun i => x * (v i*d - b*w i) - y * (v i*c - a*w i)) := by
  calc
    _ = C (a*d-b*c) + flow m v * C (x*d-y*c) + flow m w * C (y*a-x*b) := by
      simp only [map_sub,map_mul];ring
    _ = _ := by
      rw [add_assoc]
      unfold pencil flow
      rw [sum_mul,sum_mul,← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [map_sub,map_mul];ring

end
end FastLDMI.Arms
