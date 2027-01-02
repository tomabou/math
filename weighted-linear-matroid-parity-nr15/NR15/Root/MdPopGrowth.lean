import NR15.Root.MdPopGo
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo.Pop
open NR53 NR53.Branched NR53.Phys
open NR15.Stairs NR15.Root.Solo.Relaunch NR15.Run
open NR15.Flag.Lookahead NR15.Flag.Tail
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {C : ℕ} {solver : NR53.Recovery.Book.Solver F}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {j i m ℓ : ℕ}

namespace March

variable {s : March F} {t : ℝ}


theorem growth (s : March F) (solve : NR53.Recovery.Book.Solver F) (k : ℕ)
    (h : s.first+k < s.extent solve) :
    Grows s.factor s.threshold k (s.score solve (s.first+k)) := by
  induction k with
  | zero => exact .first _ _ _
  | succ k ih =>
    refine (ih (by omega)).next ?_
    by_contra! q
    have v := (s.pauses_iff solve (s.first+(k+1))).mpr ⟨by omega,by
      rw [show s.first+(k+1)-1=s.first+k by omega]
      exact q⟩
    have f := (counter_spec (s.pauses solve) (s.scale.d+1)).2.2 _ h
    rw [v] at f
    contradiction

theorem stopping (s : March F) (solve : NR53.Recovery.Book.Solver F)
    (D : ℕ) (pos : 0 < s.threshold) (length : 0 < D) (factor : 1 ≤ s.factor)
    (inside : s.first+D ≤ s.scale.d) (large : (s.scale.d+1)*s.scale.rows ≤ s.factor^D)
    (moved : ∀ k ≤ s.scale.d+1, s.total solve k ≤ k*s.scale.rows) :
    s.first < s.extent solve ∧ s.extent solve ≤ s.first+D ∧
      s.score solve (s.extent solve) ≤ s.factor * max s.threshold (s.score solve (s.extent solve-1)) := by
  have cap : s.extent solve ≤ s.first+D := by
    by_contra! h
    have b : s.score solve (s.first+D) ≤ s.factor^D :=
      NR15.Flag.Lookahead.within.trans ((moved _ (by omega)).trans
        ((Nat.mul_le_mul_right _ (by omega)).trans large))
    exact (Nat.lt_irrefl D) ((s.growth solve D h).limit pos length b factor)
  have e := s.early solve (by omega)
  exact ⟨e.1,cap,e.2⟩

end March
end NR15.Root.Cargo.Pop
