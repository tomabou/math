import FastLDMI.Global.Badge.Dense

/-! # The shadow contact across two distinct components -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

section
variable {G : Type} [DecidableEq G] {m : V → G}

def masked (m : V → G) (A : Matrix V V K) :=
  Matrix.of fun i j => if m i = m j then 0 else -A i j

theorem local_mask (y : LocalTo m L) (A : Matrix V V K) :
    gram L (masked m A) = masked m (Tape.table L A) := by
  rw [gram_eq,Tape.table,Matrix.mul_assoc]
  ext i j
  simp only [mul_apply,masked,of_apply,transpose_apply]
  split
  · rename_i t
    refine sum_eq_zero fun a _ => ?_
    by_cases z : L i a = 0
    · rw [z,zero_mul]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun b _ => ?_)
    by_cases w : L j b = 0
    · rw [w,mul_zero]
    rw [if_pos ((y z).symm.trans (t.trans (y w))),zero_mul]
  rename_i t
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : L i a = 0
  · rw [z,zero_mul,zero_mul,neg_zero]
  rw [← mul_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  by_cases w : L j b = 0
  · rw [w,mul_zero,mul_zero,neg_zero]
  rw [if_neg (by rw [← y z,← y w];exact t),neg_mul]

theorem expose (p : LocalTo m L) (h : IsUnit L.det) (M A : Matrix V V K) (w : LocalTo m M) :
    gram (M*Lᵀ) (exterior m L A) = masked m (Tape.table M A) := by
  have r : exterior m L A = masked m (Tape.table (L⁻¹)ᵀ A) := by
    ext i j
    simp [exterior,masked,Tape.table,Table.inBasis]
  rw [r,local_mask (w.mul (show LocalTo m Lᵀ from fun _ _ n => (p n).symm))]
  congr 1
  have t : M * Lᵀ * (L⁻¹)ᵀ = M := by
    rw [Matrix.mul_assoc,← transpose_mul,nonsing_inv_mul _ h,transpose_one,mul_one]
  rw [Tape.table,Tape.table,Tape.table,← Matrix.mul_assoc,← Matrix.mul_assoc,
    t,Matrix.mul_assoc,← transpose_mul,t]

end

end
end FastLDMI.Global.Badge
