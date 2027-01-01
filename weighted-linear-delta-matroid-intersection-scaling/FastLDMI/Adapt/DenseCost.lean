import FastLDMI.Adapt.Dense

/-!
# The dense cost and correctness bound

At each depth, the two calls at a split partition the original row
count. The fourth-root envelope absorbs the short-side products.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {cutoff : Bool}
variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}

def rate (C ε : ℝ) (N u : ℕ) := (1000+4*TimeSplit.fee C ε N)*N*u

theorem positive (p : 0 < n) (e : n ≤ N) (z : N ≤ u^4) : 0 < u := by
  by_contra! h
  simp [show u = 0 by omega] at z
  omega

theorem merge_cost (h : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (hn : 0 < n) (y : k ≤ N) (z : n ≤ N) (g : N ≤ u^4) (a : 1 < k) :
    mergeCost d K n k ≤ rate C ε N u*k := by
  have l := spread_cost h e K hn ((early_lt a).le.trans y) ((late_lt a).le.trans y) z g
  have r := spread_cost h e K hn ((late_lt a).le.trans y) ((early_lt a).le.trans y) z g
  have p := positive hn z g
  have t : k ≤ N*u*k :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (hn.trans_le z) p)
  rw [early_late] at l
  rw [Nat.add_comm (late k),early_late] at r
  have c := Nat.mul_le_mul_left ((100+TimeSplit.fee C ε N)*N)
    (Nat.mul_le_mul_right u (show k+1 ≤ 2*k by omega))
  have s := early_late k
  calc
    mergeCost d K n k ≤ 300*k+2*((100+TimeSplit.fee C ε N)*N*(2*k*u)) := by
      simp only [mergeCost,loopCost]
      omega
    _ ≤ _ := by unfold rate; nlinarith

variable [DecidableEq K]

theorem dense_leaf (cutoff : Bool) (hn : 0 < n) (x : Nonzero X) (a : k ≤ 1) (z : n ≤ N)
    (g : N ≤ u^4) (Z : Zones k n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) (j : ℕ)
    (C ε : ℝ) (d : Bank) :
    Layer.Valid cutoff X Z ℓ q (dense cutoff d hn X Z ℓ q).value ∧
    (dense cutoff d hn X Z ℓ q).cost ≤ (j+1)*rate C ε N u*max 1 k := by
  have p := positive hn z g
  have t : N ≤ N*u := Nat.le_mul_of_pos_right _ p
  rw [dense,dif_neg (Nat.not_lt.mpr a)]
  obtain ⟨c,r⟩ := leaf_spec cutoff hn x a Z ℓ q
  refine ⟨c,?_⟩
  apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < max 1 k by omega))
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  unfold rate
  dsimp only
  nlinarith

theorem dense_depth (cutoff : Bool) (h : Bank.Performance d ε C) (e : 0 ≤ ε) (hn : 0 < n)
    (x : Nonzero X) (y : k ≤ N) (z : n ≤ N) (g : N ≤ u^4)
    (Z : Zones k n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) {j : ℕ} (height : k ≤ 2^j) :
    Layer.Valid cutoff X Z ℓ q (dense cutoff d hn X Z ℓ q).value ∧
    (dense cutoff d hn X Z ℓ q).cost ≤ (j+1)*rate C ε N u*max 1 k := by
  induction j generalizing k q with
  | zero => exact dense_leaf cutoff hn x (by simpa using height) z g Z ℓ q _ C ε d
  | succ j ih =>
    by_cases a : 1 < k
    · have v := early_pos a
      have w := late_pos a
      rw [pow_succ] at height
      have b : early k ≤ 2^j := by unfold early; omega
      have c : late k ≤ 2^j := by unfold late; omega
      have l := ih (X:=draw X (before k)) (fun i => x _) ((early_lt a).le.trans y)
        (Z ∘ before k) (ℓ ∘ before k) q b
      let L := dense cutoff d hn (draw X (before k)) (Z ∘ before k) (ℓ ∘ before k) q
      have r := ih (carry_ne x l.1) ((late_lt a).le.trans y) (Z ∘ after k)
        (ℓ ∘ after k) L.value.out.final c
      rw [dense_split cutoff h.good hn a]
      refine ⟨combine_valid l.1 r.1,?_⟩
      have t := Nat.add_le_add (merge_cost h e K hn y z g a) (Nat.add_le_add l.2 r.2)
      rw [max_eq_right v,max_eq_right w,← Nat.mul_add,early_late] at t
      rw [max_eq_right a.le]
      refine t.trans_eq ?_
      ring
    · exact dense_leaf cutoff hn x (Nat.le_of_not_lt a) z g Z ℓ q _ C ε d

theorem dense_spec (cutoff : Bool) (h : Bank.Performance d ε C) (e : 0 ≤ ε) (hn : 0 < n)
    (x : Nonzero X) (y : k ≤ N) (z : n ≤ N) (g : N ≤ u^4)
    (Z : Zones k n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) :
    GoodAt cutoff X Z ℓ q (dense cutoff d hn X Z ℓ q).value.out ∧
    (dense cutoff d hn X Z ℓ q).cost ≤ (Scaling.bits N+1)*rate C ε N u*max 1 k := by
  have p := dense_depth cutoff h e hn x y z g Z ℓ q (y.trans (Scaling.bits_cover N).le)
  exact ⟨p.1.correct,p.2⟩

end
end FastLDMI.Adapt
