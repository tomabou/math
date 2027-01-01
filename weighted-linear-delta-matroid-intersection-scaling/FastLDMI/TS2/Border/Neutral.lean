import FastLDMI.TS2.Border.Port

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Border

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {J : Finset V}
    {B Q : Matrix V V K} {f r z : V → K} {u : K}

theorem pullReg (a : IsUnit Q.det) (b : Borderless (· ∈ J) Q)
    (p : Reg (u • (Q * B * Qᵀ)) J) : Reg B J := by
  intro z t
  have c : Borderless (· ∈ J) Qᵀ :=
    fun {_ _} k => (b (show Q _ _ ≠ 0 from k)).symm
  have h := outside c.inv t.1
  have r : ∀ j ∈ J, (Q *ᵥ B *ᵥ z) j = 0 := by
    have n := inside b (f:=B *ᵥ z) (r:=0) t.2
    simpa using n
  have v : Null (u • (Q * B * Qᵀ)) J (Qᵀ⁻¹ *ᵥ z) := by
    refine ⟨h,?_⟩
    intro j m
    change ((u • (Q * B * Qᵀ)) *ᵥ Qᵀ⁻¹ *ᵥ z) j = 0
    have k : IsUnit Qᵀ.det := by rw [det_transpose];exact a
    rw [smul_mulVec,mulVec_mulVec,Matrix.mul_assoc,mul_nonsing_inv _ k,mul_one,
      ← mulVec_mulVec,Pi.smul_apply,r _ m,smul_zero]
  have w : Qᵀ⁻¹ *ᵥ z = 0 := funext (p _ v)
  have e := congrArg (fun y => Qᵀ *ᵥ y) w
  have k : IsUnit Qᵀ.det := by rw [det_transpose];exact a
  have h : z = 0 := by simpa [mulVec_mulVec,mul_nonsing_inv _ k] using e
  exact fun i => congrFun h i

open Launch Gauge Current Recursive
variable {m : ℕ} {S : Chart (Nodes m) (Fin m) K}
    {α g : Labels m → K} {D : Finset (Fin m)} {A : PairTable m K}
    {x : Recursive.Result m K} {w : Fin m → ℕ}

theorem located (p : Valid A w x) : Localized x.gauge := by
  refine ⟨p.invertible,fun j i k n => ?_⟩
  have h : Recursive.index i = Recursive.index k := by
    by_contra z
    exact n (p.diagonal i k z)
  simp only [h]

theorem boundary (p : Valid A w x) (D : Finset (Fin m)) :
    Borderless (· ∈ D.disjSum D) x.gauge := by
  have e (j : Labels m) : j ∈ D.disjSum D ↔ Recursive.index j ∈ D := by
    cases j <;> simp [Recursive.index]
  intro i j n
  have h : Recursive.index i = Recursive.index j := by
    by_contra z
    exact n (p.diagonal i j z)
  simp only [e,h]

theorem translate_test (p : Valid A w x) (α g : Labels m → K) (D : Finset (Fin m)) :
    Offer (first x.face.chart (x.gauge *ᵥ α)) (main m) (side m)
      (source (x.gauge *ᵥ g)) (axes ∅ D) ↔ KernelTest A (D.disjSum D) α g := by
  rw [accepted p.alt,p.same,erase p.nonzero,congruent p.invertible (boundary p D)]

end Border

end
end FastLDMI.TS2
