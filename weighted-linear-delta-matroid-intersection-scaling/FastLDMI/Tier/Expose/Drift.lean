import FastLDMI.Tier.Expose.Price

/-! # Per-axis unused depth controls both price directions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


structure Strength (s : ℕ) (q : V → ℤ) (x : Traverse.State V K) (A : Matrix V V K) : Prop where
  unit : IsUnit A.det
  forward : ∀ ⦃i j⦄, A i j ≠ 0 → x.q i ≤ q j + (s:ℤ) - x.depth i
  back : ∀ ⦃i j⦄, A⁻¹ i j ≠ 0 → q i ≤ x.q j + (s:ℤ) - x.depth j

theorem steady (v : Traverse.Valid (policy s) x a b) :
    Strength s x.q x (1 : Matrix V V K) := by
  refine ⟨by simp,?_,?_⟩
  · intro i j n
    have h := Respects.one x.q n
    have k := depth v i
    omega
  intro i j n
  simp only [inv_one] at n
  have h := Respects.one x.q n
  have k := depth v j
  omega

theorem Strength.drift (v : Traverse.Valid (policy s) x a b) (u : Strength s q x A)
    (g : V → V) : WeakPrice.Drift q ⟨g,x.q,A⟩ (s:ℤ) := by
  refine ⟨?_,?_,u.unit⟩
  · intro i j n
    exact (u.forward n).trans (sub_le_self _ (v.nonneg _))
  intro i j n
  exact (u.back n).trans (sub_le_self _ (v.nonneg _))

namespace Opens
variable (o : Opens s a b P x L h l z N)
include o

theorem difference (i : V) :
    let y := descend x h l z
    x.q i ≤ y.q i + y.depth i - x.depth i ∧ y.q i ≤ x.q i + y.depth i - x.depth i := by
  dsimp only
  by_cases r : x.m i = h
  · have k := o.opened.positive
    rw [lower_q r,o.link.prices i r,
      show (descend x h l z).depth i = x.depth i+l from if_pos r]
    change let g := if i = h then z.below.q i + l else z.below.q i - l
           g ≤ _ ∧ _ ≤ g + _ - _
    dsimp only
    split <;> omega
  rw [higher_q r,show (descend x h l z).depth i = x.depth i from if_neg r]
  omega

theorem equal (t : x.m i = x.m j) :
    (descend x h l z).depth i = (descend x h l z).depth j := by
  have k := o.opened.valid.equal _ _ t
  simp only [Traverse.descend,k,t]

theorem strength (p : Strength s q (descend x h l z) A) :
    Strength s q x (F (write x h l z) * A) := by
  refine ⟨by rw [det_mul];exact o.unit.mul p.unit,?_,?_⟩
  · intro i j v
    rw [Matrix.mul_apply] at v
    obtain ⟨k,_,w⟩ := exists_ne_zero_of_sum_ne_zero v
    obtain ⟨f,n⟩ := mul_ne_zero_iff.mp w
    have r := o.filtered f
    have u := p.forward n
    have d := o.equal (o.aligned_f f)
    have c := (o.difference i).1
    omega
  intro i j v
  rw [Matrix.mul_inv_rev,Matrix.mul_apply] at v
  obtain ⟨k,_,w⟩ := exists_ne_zero_of_sum_ne_zero v
  obtain ⟨n,f⟩ := mul_ne_zero_iff.mp w
  have r := o.filtered.inv rfl f
  have u := p.back n
  have d := o.equal (o.aligned_f.inverse f)
  have c := (o.difference j).2
  omega

end Opens
end
end FastLDMI.Tier.Expose
