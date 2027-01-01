import FastLDMI.Rebuild.Tilt
import FastLDMI.Numeric.Metric

/-!
# The strong price bound on contacts between locations

Both signs of a coordinate are shifted by twice its distance from
a fixed location. Varying that location gives the exact bound in LC1.
This proof avoids expanding a formal series for the changed graph.
-/

open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI
namespace Numeric.Tree
variable {T I : Type}
theorem metric_triangle (F : Tree T I) (i j k : I) :
    F.metric i k ≤ F.metric i j + F.metric j k := by
  simp only [metric,← sum_add_distrib]
  exact sum_le_sum fun e _ => by unfold split; split_ifs <;> grind
end Numeric.Tree
namespace Polar
open Bundle
noncomputable section
variable {T V I K : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype I] [DecidableEq I]
  {A B L M : Matrix V V K} {U R : Change V K} {q r s d : V → ℤ}
  {g : V → I} {C : Changes g K} {F : Numeric.Tree T I}

def Located (F : Numeric.Tree T I) (g : V → I) (q : V → ℤ) (B : Matrix V V K) :=
  ∀ ⦃i j⦄, B i j ≠ 0 → 2 * (F.metric (g i) (g j) : ℤ) ≤ q i + q j

def offset (F : Numeric.Tree T I) (g : V → I) (x : I) (i : V) :=
  2 * (F.metric (g i) x : ℤ)

namespace Located

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem base (x : Located F g q B) : Respects (-q) q B := by
  intro i j n
  have := x n
  simp only [Pi.neg_apply]; omega

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem iff_tilt : Located F g q B ↔
    ∀ x : I, Respects (-q+offset F g x) (q+offset F g x) B := by
  constructor
  · intro u x i j n
    have := u n
    have b := F.metric_triangle (g i) (g j) x
    simp only [Pi.add_apply,Pi.neg_apply,offset]; omega
  · intro e i j n
    have t := e (g j) n
    simp only [Pi.add_apply,Pi.neg_apply,offset,Numeric.Tree.metric_self] at t; omega

theorem pivot (x : Located F g r A) (b : Between g B) (a : Alt A)
    (m : ∀ i, Iso (C i)) (e : Preserves q r (slide B * weave g C * (slide A)⁻¹))
    (w : Horizontal (slide B * weave g C * (slide A)⁻¹))
    (j : ∑ i, q i = ∑ i, r i) : Located F g q B := by
  refine iff_tilt.mpr fun t => tilt_merge b a m e w j ?_ x.base (iff_tilt.mp x t)
  intro i j y; simp only [offset,y]

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem tight_same (x : Located F g q B) (p : F.Positive) (f : F.Shape)
    (t : ∀ i, g i ∈ F.verts) {i j} (e : tight q B i j ≠ 0) : g i = g j := by
  have u := lead_weight e
  unfold tight at e
  rw [lead_eq u] at e
  by_contra d
  have m := f.metric_pos p (t i) (t j) d
  have h := x e
  rw [Pi.neg_apply] at u; omega

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem move {G : Numeric.Tree T I} {a : I → ℤ}
    (x : Located F g q B)
    (shorten : ∀ i j, g i ≠ g j →
      2 * (G.metric (g i) (g j) : ℤ) + a (g i) + a (g j) ≤ 2 * (F.metric (g i) (g j) : ℤ))
    (price : ∀ i j, M i j ≠ 0 → g i = g j ∧ q i ≤ r j + a (g j))
    (inside : ∀ i j, g i = g j → A i j ≠ 0 → 0 ≤ r i + r j)
    (cross : ∀ i j, g i ≠ g j → A i j = (Mᵀ * B * M) i j) : Located G g r A := by
  intro i j n
  by_cases d : g i = g j
  · rw [d,Numeric.Tree.metric_self,Nat.cast_zero,mul_zero]; exact inside _ _ d n
  rw [cross i j d,Matrix.mul_apply] at n
  obtain ⟨k,_,u⟩ := exists_ne_zero_of_sum_ne_zero n
  have ⟨m,v⟩ := mul_ne_zero_iff.mp u
  rw [Matrix.mul_apply] at m
  obtain ⟨l,_,w⟩ := exists_ne_zero_of_sum_ne_zero m
  have ⟨z,h⟩ := mul_ne_zero_iff.mp w
  obtain ⟨f,y⟩ := price _ _ v
  obtain ⟨e,b⟩ := price l i z
  have t := x h
  rw [e,f] at t
  have := shorten i j d
  omega

end Located
end
end Polar
end FastLDMI
