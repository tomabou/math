import FastLDMI.Arms.Terminals

/-! # Conormal description of the vacuum and the two-column alternatives -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Point
open Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V} {p : Point h K} {u : H V → K}

theorem vacuum (e : p.vec = Star.unitVec K h) (m : On p.plane u) :
    pos u = 0 := by
  obtain ⟨⟨t,g⟩,a⟩ := (p.ray.on_iff p.valid).mp m
  rw [e,Star.unit_dot] at a
  ext i
  by_cases n : i = h
  · subst i
    simpa [Y,bot,flat,other,spot,pos] using a
  rw [e] at g
  simpa [X,top,flat,spot,pos,n,Star.delta,Ne.symm n] using congrFun g i

theorem along (e : p.vec h = 0) (m : On p.plane u) :
    (∃ a b : K, pos u = a • Star.unitVec K h + b • p.vec) ∧
      mom u h = 0 ∧ p.vec ⬝ᵥ mom u = 0 := by
  obtain ⟨⟨t,g⟩,a⟩ := (p.ray.on_iff p.valid).mp m
  refine ⟨⟨pos u h,t,?_⟩,?_,?_⟩
  · ext i
    by_cases n : i = h
    · subst i; simp [e]
    simpa [X,top,flat,spot,pos,n,Star.delta,Ne.symm n] using congrFun g i
  · simpa [X,top,flat,spot,mom,e] using congrFun g h
  · rw [← a,dotProduct,dotProduct]
    apply sum_congr rfl
    intro i _
    by_cases n : i = h
    · subst i; rw [e,zero_mul,zero_mul]
    simp [Y,bot,flat,other,spot,n,mom]

theorem free (e : p.vec h = 0) {a b : K}
    (g : a • Star.unitVec K h + b • p.vec = 0) : a = 0 ∧ b = 0 := by
  have z : a = 0 := by simpa [Star.delta,e] using congrFun g h
  rw [z,zero_smul,zero_add] at g
  exact ⟨z,(smul_eq_zero.mp g).resolve_right p.ray.ne⟩

end FastLDMI.Arms.Point
