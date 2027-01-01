import FastLDMI.DTree.Rapid.Divide

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

/-! # Total size of the smaller calls

All alternatives of each light child occur in the same slot list.
The heavy child does not enter this count.
-/

omit [Fintype I] [Fintype T] [DecidableEq V] [DecidableEq T] [DecidableEq R] in
theorem fits_in {ψ : R → V} (z : ∀ x, ψ (p.lookup j x) = x.val) :
    Fintype.card (Part g j) ≤ Fintype.card (Part (g ∘ ψ) j) := by
  let f : Part g j → Part (g ∘ ψ) j :=
    fun x => ⟨p.lookup j x,by rw [Function.comp_apply,z];exact x.property⟩
  exact Fintype.card_le_of_injective f (fun x y e => Subtype.ext <|
    (z x).symm.trans ((congrArg ψ (congrArg Subtype.val e)).trans (z y)))

omit [DecidableEq V] [DecidableEq T] [DecidableEq R] in
theorem fit {ψ : R → V} (nd : l.Nodup)
    (e : ∀ j ∈ l, ∀ x, ψ (p.lookup j x) = x.val) :
    mass g l ≤ p.slots.len := by
  have a : (∑ j ∈ l.toFinset,Fintype.card (Part g j)) ≤ Fintype.card R := by
    refine (sum_le_sum (s:=l.toFinset) (g:=fun j => Fintype.card (Part (g ∘ ψ) j))
      (fun j h => fits_in (e j (List.mem_toFinset.mp h)))).trans ?_
    apply (sum_le_sum_of_subset (subset_univ _)).trans
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv (g ∘ ψ))).le
  have b := card_le_univ l.toFinset
  unfold mass load
  rw [← Index.list_sum _ nd,sum_add_distrib,sum_const,smul_eq_mul]
  simp only [Index.length,Slots,Axes,Fintype.card_sum]
  omega

theorem tax_bound (e : m ≤ n) (q : k ≤ m) :
    tax n m k ≤ 8000*(Nat.log 2 n+1)*(n+1)^2 := by
  have a : (2*k-1)*(n+1) ≤ 2*(n+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  have b := Nat.mul_le_mul (depth_le (q.trans e)) (Nat.pow_le_pow_left (Nat.succ_le_succ e) 2)
  unfold tax
  refine (Nat.mul_le_mul_left 2000 (Nat.add_le_add a b)).trans ?_
  linarith only [Nat.zero_le (Nat.log 2 n*(n+1)^2)]

end Rapid

end
end FastLDMI.DTree
