import FastLDMI.Odd.LocalCost

/-!
# Two charges for the same complete chain readout
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}

variable {M : ℕ} [DecidableEq K]
def tariff (B C ε : ℝ) (N : ℕ) := 512+2*layer B C ε N+2*TimeSplit.fee C ε N

theorem chain_thin (h : Realizes gk ε S T D₁ C) (v : P.Valid) (q : Chosen D g)
    (a : P.Covers D) (k : p ≤ N) (c : m+2 ≤ N) (r : d ≤ N) (w : N ≤ M^2) :
    P.Gives (chain gk.wide gk.menu P g).value ∧
    (chain gk.wide gk.menu P g).cost ≤ tariff D₁ C ε N*N*(p+1+2*M*m) := by
  let j := min M N
  have b : N ≤ j^4 := by
    by_cases e : M ≤ N
    · rw [show j = M from min_eq_left e]
      have : 0 < M := by by_contra! x; simp [show M = 0 by omega] at w; omega
      exact w.trans (Nat.pow_le_pow_right this (by decide))
    rw [show j = N from min_eq_right (le_of_not_ge e)]
    exact Nat.le_self_pow (by decide) _
  have y : 0 < j := by by_contra! t; simp [show j = 0 by omega] at b; omega
  obtain ⟨x,t⟩ := chain_spec h v q a c b
  have f := TimeSplit.thin h.menu h.positive.le K (by omega : 0 < N) r (q.le.trans r) k w
  have z : p+1+m ≤ p+1+2*M*m := by
    have l : 0 < M := y.trans_le (min_le_left ..)
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
  have u : j*area m p ≤ 2*N*(p+1+2*M*m) :=
    common_area (le_trans (min_le_left ..) (by omega)) (min_le_right ..) c k
  exact ⟨x,t.trans (chainCost_le y k c r z u f)⟩

theorem chain_wide (h : Realizes gk ε S T D₁ C) (v : P.Valid) (q : Chosen D g)
    (a : P.Covers D) (k : p ≤ N) (c : m+2 ≤ N) (r : d ≤ N) (w : N ≤ u^4) :
    P.Gives (chain gk.wide gk.menu P g).value ∧
    (chain gk.wide gk.menu P g).cost ≤ tariff D₁ C ε N*N*((p+m+1)*u) := by
  have y : 0 < u := by by_contra! t; simp [show u = 0 by omega] at w; omega
  obtain ⟨x,t⟩ := chain_spec h v q a c w
  have f := TimeSplit.wide h.menu h.positive.le K (by omega : 0 < N) r (q.le.trans r) k w
  have z : p+1+m ≤ (p+m+1)*u :=
    le_trans (by omega : p+1+m ≤ p+m+1) (Nat.le_mul_of_pos_right _ y)
  have b : u*area m p ≤ 2*N*((p+m+1)*u) := by
    apply (Nat.mul_le_mul_left u (ordinary_area c k)).trans
    exact le_of_eq (by ring)
  exact ⟨x,t.trans (chainCost_le y k c r z b f)⟩

end
end FastLDMI.Odd
