import FastLDMI.DTree.Dispatch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

variable {α : Fin k} {p : Processor K} {M N : ℕ} {U : ℝ} {exec : Inquiry V K}
    {φ : V → ℕ} {r : W → K}

/-! # The node charge includes the explicit row operations and directory -/

def extras (b A x : ℕ) := 1000*(b+1)*(A+1) + 1000*x

omit [DecidableEq I] in
theorem paid {b A x k a c : ℕ} {f : I → ℕ}
    (u : 1 ≤ U) (h : (c:ℝ) ≤ nodeFee U b A M k + ∑ i, U * (f i:ℝ))
    (v : (∑ i, f i) + (b+1)*stipend M A k + 1000*x ≤ a) :
    ((c+extras b A x:ℕ):ℝ) ≤ U * (a:ℝ) := by
  have k₀ : 20000000000*(b+1)*(A+1+M*(k+1)) + ∑ i, f i + extras b A x ≤ a := by
    unfold extras
    unfold stipend at v
    nlinarith [Nat.zero_le (b*A),Nat.zero_le (b*M*k),Nat.zero_le (M*k),Nat.zero_le (b*M)]
  rw [nodeFee,← mul_sum,← mul_add,← Nat.cast_sum,← Nat.cast_add] at h
  rw [Nat.cast_add]
  refine (add_le_add h (le_mul_of_one_le_left (by positivity) u)).trans ?_
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k₀) (zero_le_one.trans u)

theorem charged (z : Route.Locus policy J) (w : Warp (J α) ρ o h)
    {u : Registry (down (J α) ρ)} (a : Registry.Active J α ρ u)
    {c : Replies (down (J α) ρ) K} {b : Answer W K} (e : b.chosen = choices c)
    {n : ℕ} (g : 1 ≤ U)
    (l : (n:ℝ) ≤ nodeFee U (small (down (J α) ρ)) (Fintype.card W) M
        (b.chosen.card+u.busy.card) +
        ∑ i, price U M J α ρ (down (J α) ρ) i (c i)) :
    ((n + extras (small (down (J α) ρ)) (Fintype.card W) (area (J α)):ℕ):ℝ) ≤
      U * (reserve M J (α.val+1) ρ (react (J α) ρ o h b):ℝ) :=
  paid g l (reserve_up z w a e)

theorem enough {m a x b s y u z c : ℕ} (q : s ≤ 9+20*a) (p : y ≤ 200*(b+1)*(a+1))
    (r : u ≤ 78+39*a+80*x) (d : z ≤ 41+80*x) (o : c ≤ 100) :
    s+y+u+m+z+c ≤ m + extras b a x := by
  unfold extras
  nlinarith [Nat.zero_le (b*a)]

end
end FastLDMI.DTree
