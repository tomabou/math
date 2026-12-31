import Rank2.Forest.ExposureOff

/-! A rank-one interaction minor is exactly the corresponding
terminal pairing with the raw error. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


variable {E : Mat2 K}

theorem hit_flip (hl : Local a C b P) (ha : Active a b P) (hi : P i = true)
    (hj : P j = true) : hit a C b j i = -hit a C b i j := by
  have hf := hl.framed ha
  rw [hf.hit C hj hi,hf.hit C hi hj]
  exact hf.skew hl hi hj

theorem hit_reverse (hl : Local a C b P) (ha : Active a b P) (hi : P i = true)
    (hj : P j = true) (he : hit a C b i j ≠ 0) : hit a C b j i ≠ 0 := by
  rw [hit_flip hl ha hi hj]
  exact neg_ne_zero.mpr he

def Equal (a : Left m K) (C : Mid m K) (b : Right m K) (x r u t : Fin m) :=
  hit a C b u t*hit a C b x r = hit a C b u r*hit a C b x t

theorem Equal.reverse (h : Equal a C b x r u t) (hl : Local a C b P) (ha : Active a b P)
    (hx : P x = true) (hr : P r = true) (hu : P u = true) (ht : P t = true) :
    Equal a C b r x t u := by
  unfold Equal
  rw [hit_flip hl ha hu ht,hit_flip hl ha hx hr,hit_flip hl ha hx ht,hit_flip hl ha hu hr,
    neg_mul_neg,neg_mul_neg,mul_comm (hit a C b x t)]
  exact h

theorem Fault.test (h : Fault a C b x r u t E)
    (hf : Framed a b P F G) (hx : P x = true) (hr : P r = true)
    (hu : P u = true) (ht : P t = true) (he : hit a C b x r ≠ 0) :
    row a u*E*col b t = 0 ↔ Equal a C b x r u t := by
  have hh : (row a u*E*col b t) () () = (G u*E*F t) 1 0 := by
    rw [hf.input_mul ht,hf.output_mul hu]
    simp [Matrix.mul_apply]
  rw [scalar_eq_zero,hh,h.coordinates hf hx hr hu ht he,Equal,
    hf.hit C hu ht,hf.hit C hx hr,hf.hit C hu hr,hf.hit C hx ht]
  rw [hf.hit C hx hr] at he
  rw [residual,Matrix.sub_apply,sub_eq_zero]
  change cells F C G u t 1 0 = cells F C G u r 1 0*cells F C G x t 1 0*
    (cells F C G x r 1 0)⁻¹ ↔ _
  rw [← div_eq_mul_inv,eq_div_iff he]

theorem Fault.opposite (h : Fault a C b r x t u E) (hl : Local a C b P) (ha : Active a b P)
    (hx : P x = true) (hr : P r = true) (hu : P u = true) (ht : P t = true)
    (he : hit a C b x r ≠ 0) :
    (col b u)ᵀ * Eᵀ * (row a t)ᵀ = 0 ↔ Equal a C b x r u t := by
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,transpose_zero,← Matrix.mul_assoc,
    h.test (hl.framed ha) hr hx ht hu (hit_reverse hl ha hx hr he)]
  exact ⟨fun hh => hh.reverse hl ha hr hx ht hu,fun hh => hh.reverse hl ha hx hr hu ht⟩

end Rank2.Expose

