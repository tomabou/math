import FastLDMI.Rise.Dual

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Rise
open Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h i j k : V}
  {P R : Rep V K} {A : Matrix V V K} {x y : H V → K} {f r : V → K} {q : V → ℤ}
  {J : Finset V} {T S : Table V K} {b : ℤ}

theorem show_position (p : Plane P) (d : Polar.Even P) (t : Tests P h f) :
    ∃ j, f j ≠ 0 ∧ Shows P (pattern j h) := by
  obtain ⟨u,x,y,n⟩ := over p d h
  have z : f ⬝ᵥ X h u ≠ 0 := fun e => n (t _ x y e)
  obtain ⟨j,_,a⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨v,w⟩ := mul_ne_zero_iff.mp a
  exact ⟨j,v,t.single p x y w⟩

def tier (q : V → ℤ) (b : ℤ) (f : V → K) : V → K := fun i => if q i = b then f i else 0

theorem tier_ne (e : tier q b f i ≠ 0) : q i = b ∧ f i ≠ 0 := by
  by_cases d : q i = b
  · exact ⟨d,by simpa only [tier,if_pos d] using e⟩
  exact (e (if_neg d)).elim

theorem pattern_pair (e : i ≠ h) : pattern i h = {i,h} := by
  ext j; simp only [pattern,mem_symmDiff,mem_insert,mem_singleton]; grind

theorem pattern_bill (e : i ≠ h) (q : V → ℤ) : cost q (pattern i h) = q i + q h :=
  by rw [pattern_pair e,cost,sum_pair e]

theorem pattern_a (q : V → ℤ) (e : i ≠ h) : scale q (pattern i h) i = q i :=
  by simp [pattern_pair e,scale,spot,price]

theorem pattern_b (q : V → ℤ) (e : j ≠ i) (u : j ≠ h) :
    scale q (pattern i h) j = -q j :=
  by simp [pattern,scale,spot,price,mem_symmDiff,e,u]

theorem tier_dot (p : Alt A) (a : Respects (-scale q (pattern i h)) (scale q (pattern i h)) A)
    (e : i ≠ h) (d : f h = 0) (l : ∀ j, f j ≠ 0 → q i ≤ q j) :
    tier q (q i) f ⬝ᵥ stem i (tight (scale q (pattern i h)) A) = f ⬝ᵥ stem i A := by
  refine sum_congr rfl fun j _ => ?_
  by_cases u : j = i
  · subst j
    rw [tier,if_pos rfl,stem_cell,stem_cell,tight_apply]
    simp [p.diag]
  by_cases z : f j = 0
  · simp [tier,z]
  have v : j ≠ h := fun y => z (y ▸ d)
  rw [tier,stem_cell,stem_cell,if_neg (Ne.symm u),zero_add,zero_add,
    tight_apply,pattern_a q e,pattern_b q u v]
  by_cases w : q j = q i
  · simp [w]
  have b : A j i = 0 := by
    by_contra g
    have r := a g
    rw [Pi.neg_apply,pattern_a q e,pattern_b q u v] at r
    have := l j z; omega
  simp [w,b]


end
end FastLDMI.Rise
