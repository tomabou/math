import FastLDMI.Global.Marked.Request

/-! # Transport of location fares through positive repricing -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

theorem contact (f : Forest (plant F) All X L) {i j}
    (h : X.m i ≠ X.m j) : X.B i j = table F L i j := by
  have w := congrFun (congrFun (f.contact (Span.all _)) i) j
  simp only [exterior,of_apply,Function.comp_apply,id_eq,if_neg h] at w
  exact w

namespace RiseStep

variable (z : RiseStep F Q X Y L J) (mat : F.mat = Q.mat)
include z

theorem aligned : LocalTo X.m (L * J⁻¹) := by
  apply LocalTo.mul (z.repair.old.localMap (Span.all _))
  apply LocalTo.inv
  intro i j b
  change X.m i = X.m j
  rw [← z.roots i,← z.roots j,z.repair.new.block i j trivial trivial b]

theorem rights : Respects X.q Y.q (L * J⁻¹) :=
  z.repair.above.above

include mat

theorem change : table Q J = (L * J⁻¹)ᵀ * table F L * (L * J⁻¹) := by
  have e : (plant F).mat = (plant Q).mat := congrArg Matrix.of mat
  have c : L⁻¹ * (L * J⁻¹) = J⁻¹ := by
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul L (z.repair.old.unit (Span.all _)),Matrix.one_mul]
  generalize (L * J⁻¹) = A at c ⊢
  rw [table,table,Table.inBasis,Table.inBasis,e,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,c,Matrix.mul_assoc _ L⁻¹ A,c]

variable {G₀ : Type} {p : Axes T I → G₀} {f : G₀ → G₀ → ℤ}

theorem placed (h : Placed p f X.toBed) (u : ∀ i, f (p i) (p i) = 0) :
    Placed p f Y.toBed := by
  refine ⟨fun i => ?_,?_⟩
  · rw [← h.fixed (Y.m i),z.roots,h.fixed]
  intro i j b
  by_cases c : X.m i = X.m j
  · have w := z.repair.new.price i j trivial trivial b
    have v : p i = p j := by rw [← h.fixed i,← h.fixed j,c]
    rw [v,u]
    omega
  have n : Y.m i ≠ Y.m j := fun e => c (by rw [← z.roots i,← z.roots j,e])
  rw [contact z.repair.new n,z.change mat,Matrix.mul_apply] at b
  obtain ⟨a,_,b⟩ := exists_ne_zero_of_sum_ne_zero b
  obtain ⟨b,r⟩ := mul_ne_zero_iff.mp b
  rw [Matrix.mul_apply] at b
  obtain ⟨k,_,b⟩ := exists_ne_zero_of_sum_ne_zero b
  obtain ⟨t,w⟩ := mul_ne_zero_iff.mp b
  rw [transpose_apply] at t
  have v : X.m k ≠ X.m a := by rw [z.aligned t,z.aligned r]; exact c
  rw [← contact z.repair.old v] at w
  have e := h.price w
  rw [←h.fixed k,←h.fixed a,z.aligned t,z.aligned r,h.fixed,h.fixed] at e
  exact e.trans (add_le_add (z.rights t) (z.rights r))

end RiseStep

end
end FastLDMI.Global.Marked
