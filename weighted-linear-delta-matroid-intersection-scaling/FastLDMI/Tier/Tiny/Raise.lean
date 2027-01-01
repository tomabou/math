import FastLDMI.Tier.Tiny.Pocket

/-! # The local fee change is supported on the changed axes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


structure Raise (P Q : Book V K) (D J : Finset V) : Prop where
  same : Q.mate = P.mate
  back : Function.Involutive P.mate
  closed : ∀ i, P.mate i ∈ D ↔ i ∈ D
  real : ∀ i ∈ D, P.mate i ≠ i
  subset : J ⊆ D
  price : ∀ i, Q.pay i = P.pay i + if i ∈ J then 4 else 0

namespace Raise
variable (g : Raise P Q D J)
include g

theorem old (i : V) (h : i ∉ D) : Q.pay i = P.pay i := by
  rw [g.price,if_neg (mt (@g.subset i) h),add_zero]

theorem total (C : Finset V) :
    (∑ i ∈ C, (Q.pay i - P.pay i)) ≤ (4:ℤ) * (D ∩ C).card := by
  classical
  have s : ∀ i ∈ C, (Q.pay i - P.pay i) ≤ if i ∈ D then 4 else 0 := by
    intro i _
    rw [g.price]
    by_cases a : i ∈ J
    · rw [if_pos a,if_pos (g.subset a)]; omega
    rw [if_neg a]; split <;> omega
  apply le_trans (sum_le_sum s)
  rw [← sum_filter,show C.filter (· ∈ D) = D ∩ C by ext; simp [and_comm],
    sum_const,nsmul_eq_mul,mul_comm]

theorem even (i : V) : (Q.pay i - P.pay i) % 2 = 0 := by
  rw [g.price]
  split <;> omega

theorem monotone (c : V → Prop) (s : Alt X) :
    Rise.Raise (P.plain X) (Q.plain X) c := by
  refine ⟨s,rfl,g.back,g.same,?_⟩
  intro i x
  change P.pay i ≤ Q.pay i
  rw [g.price]
  split <;> omega

end Raise

end
end FastLDMI.Tier.Tiny
