import NR15.Root.MdPopPace
import NR15.Root.MdPopGrowth
import NR15.Root.MdPopSeries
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

open NR15.Flag.StaticCost
variable {h : Pitch} {n p r i j B d k l e a T₀ : ℕ} {X J Y : Selection p}

namespace March
variable {s : March F}


def Purchased (s : March F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F)
    (C B k : ℕ) :=
  ∀ j < k, ∃ l,
    Ready (s.order solver j) δ solver C
      (price δ s.scale j (s.due solver j) B (toll s.scale j (s.total solver j)) l) ∧
    toll s.scale j (s.total solver j) + 32*l ≤ toll s.scale k (s.total solver k)

theorem Purchased.start (s : March F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F)
    (C B : ℕ) : s.Purchased δ solver C B 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem Purchased.step
    (v : s.Purchased δ solver C B k)
    (fee : Ready (s.order solver k) δ solver C
      (price δ s.scale k (s.due solver k) B (toll s.scale k (s.total solver k)) l))
    (charge : toll s.scale k (s.total solver k) + 32*l ≤ toll s.scale (k+1) (s.total solver (k+1))) :
    s.Purchased δ solver C B (k+1) := by
  intro i h
  rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl|m
  · exact ⟨l,fee,charge⟩
  obtain ⟨w,t,b⟩ := v i m
  exact ⟨w,t,b.trans ((Nat.le_add_right _ _).trans charge)⟩

theorem due_le (s : March F) (solve : NR53.Recovery.Book.Solver F)
    (lt : j < k) : s.due solve j ≤ s.bill solve k := by
  have m : Monotone (s.bill solve) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [bill]
    exact Nat.le_add_right _ _
  exact (show s.due solve j ≤ s.bill solve (j+1) by rw [bill];exact Nat.le_add_left _ _).trans (m lt)

def amount (s : March F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F) (B : ℕ) :=
  opening δ s.scale.N s.scale.H (s.scale.width (s.extent solver)) (s.bill solver (s.extent solver)) B
    (ceiling s.scale (s.total solver (s.extent solver)))

theorem Purchased.cleared (v : s.Purchased δ solver C B (s.extent solver))
    (size : ∀ j ≤ s.scale.d, Conditions s.scale j s.n s.p s.r B)
    (dt : 0 < δ) : s.Cleared δ solver C (s.amount δ solver B) := by
  intro j t
  obtain ⟨l,a,c⟩ := v j t
  have hi := s.end_bound solver
  exact ⟨_,a,opening_mono dt (widths size t hi) (s.due_le solver t) (c.trans (toll_limit hi _))⟩

end March
end NR15.Root.Cargo.Pop
