import FastLDMI.Odd.Group.Block

/-!
# One induction rule for two cost estimates
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}
variable {u M N α : ℕ} {gk : Kernels} {ε B C T H : ℝ}

theorem setup_le (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p)
    (a : p ≤ N) (f : d+2 ≤ N) :
    setup S l j+3 ≤ 512*N*((rows l j).size+1+(axes S l j).size) := by
  have z := compact_le (bucket l j)
  have t := compact_le (active S l j)
  unfold setup rowPrice axisPrice rows axes gatherPrice rowsCost loopCost
  nlinarith

variable [DecidableEq K]

structure Rule (s : Seed) (bank : Bank) (K : Type) [Field K] [DecidableEq K]
    (N u M α : ℕ) : Prop where
  upos : 0 < u
  mpos : 0 < M
  use : ∀ {p d m : ℕ} {P : Problem K d p} {D : Flags d} {g : Fin m → Fin d},
    P.Valid → Chosen D g → P.Covers D → p ≤ N → d+2 ≤ N →
    P.Gives (chain s bank P g).value ∧
    (chain s bank P g).cost ≤ α*N*(u*(p+1)+M*m)

theorem thin (K : Type) [Field K] [DecidableEq K] (h : Realizes gk ε H T B C)
    (w : N ≤ M^2) (f : 0 < N) :
    Rule gk.wide gk.menu K N 1 (2*M) (tariff B C ε N) := by
  have m : 0 < M := by by_contra! y; simp [show M = 0 by omega] at w; omega
  refine ⟨by decide,by omega,?_⟩
  intro p d r P D g a b c e j
  have := b.le
  rw [Nat.one_mul]
  exact chain_thin h a b c e (by omega) (by omega) w

theorem wide (K : Type) [Field K] [DecidableEq K] (h : Realizes gk ε H T B C)
    (w : N ≤ u^4) (f : 0 < N) :
    Rule gk.wide gk.menu K N u u (tariff B C ε N) := by
  have m : 0 < u := by by_contra! y; simp [show u = 0 by omega] at w; omega
  refine ⟨m,m,?_⟩
  intro p d r P D g a b c e j
  have := b.le
  rw [show u*(p+1)+u*r = (p+r+1)*u by ring]
  exact chain_wide h a b c e (by omega) (by omega) w

theorem Rule.block (h : Rule s bank K N u M α) (t : Sorted P) (a : p ≤ N)
    (f : d+2 ≤ N) (j : Fin p) :
    let l := leader P.sets
    let y := one s bank P l j
    y.value.Good P l j ∧
    y.cost+3 ≤ (512+α)*N*(u*((rows l j).size+1)+M*(axes P.sets l j).size) := by
  let l := leader P.sets
  obtain ⟨x,c⟩ := h.use (t.valid j) (compact_chosen _) (t.covers j) ((rows_le _ _).trans a) f
  simp only [one_eq]
  refine ⟨⟨rfl,x⟩,?_⟩
  have b : (rows l j).size+1+(axes P.sets l j).size ≤
      u*((rows l j).size+1)+M*(axes P.sets l j).size :=
    Nat.add_le_add (Nat.le_mul_of_pos_left _ h.upos) (Nat.le_mul_of_pos_left _ h.mpos)
  have z := (setup_le P.sets l j a f).trans (Nat.mul_le_mul_left _ b)
  rw [Nat.add_mul,Nat.add_mul]
  rw [Nat.add_right_comm]
  exact Nat.add_le_add z c

end
end FastLDMI.Odd.Group
