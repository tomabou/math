import FastLDMI.Ground.Turn

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}

abbrev Split (D : Finset V) (A : Matrix V V K) := Borderless (fun i => i ∈ D) A
def blend (D : Finset V) (A B : Matrix V V K) :=
  Matrix.of fun i j => if i ∈ D then B i j else A i j

theorem tr (a : Split D A) (b : Split D B) :
    (blend D A B)ᵀ = blend D Aᵀ Bᵀ := by
  ext i j
  simp only [blend,transpose_apply,of_apply]
  split
  next h =>
    split
    · rfl
    next g =>
      have z : A j i = 0 := by by_contra t; exact g ((a t).mp h)
      have y : B j i = 0 := by by_contra t; exact g ((b t).mp h)
      rw [z,y]
  next h =>
    split
    next g =>
      have z : A j i = 0 := by by_contra t; exact h ((a t).mpr g)
      have y : B j i = 0 := by by_contra t; exact h ((b t).mpr g)
      rw [z,y]
    rfl

theorem left (a : Split D A) (b : Split D B) (x y : V → K) :
    blend D A B *ᵥ swapOn D x y = swapOn D (A *ᵥ x) (B *ᵥ y) := by
  ext i
  rw [swapOn,mulVec,dotProduct]
  split
  next u =>
    apply sum_congr rfl
    intro j _
    simp only [blend,of_apply,if_pos u,swapOn]
    by_cases z : B i j = 0
    · rw [z,zero_mul,zero_mul]
    rw [if_pos ((b z).mp u)]
  next u =>
    apply sum_congr rfl
    intro j _
    simp only [blend,of_apply,if_neg u,swapOn]
    by_cases z : A i j = 0
    · rw [z,zero_mul,zero_mul]
    rw [if_neg (mt (a z).mpr u)]

theorem exch (a : Split D L) (x y : V → K) :
    Ground.turn D L *ᵥ swapOn D x y = swapOn D (L *ᵥ x) ((L⁻¹)ᵀ *ᵥ y) :=
  left a a.inv.tr x y

theorem back (a : Split D L) (u : IsUnit L.det) (x y : V → K) :
    (Ground.turn D L)ᵀ *ᵥ swapOn D ((L⁻¹)ᵀ *ᵥ y) (L *ᵥ x) = swapOn D y x := by
  change (blend D L (L⁻¹)ᵀ)ᵀ *ᵥ _ = _
  rw [tr a a.inv.tr,transpose_transpose,left a.tr a.inv,mulVec_mulVec,mulVec_mulVec,
    ← transpose_mul,nonsing_inv_mul _ u,transpose_one,one_mulVec,one_mulVec]

end
end FastLDMI.Conjugate
