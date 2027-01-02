import NR15.Root.MdPopLadder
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


def counter (halt : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let i := counter halt t
    if halt i then i else i+1

theorem counter_spec (halt : ℕ → Bool) (t : ℕ) :
    counter halt t ≤ t ∧
    (counter halt t < t → halt (counter halt t) = true) ∧
    ∀ i < counter halt t, halt i = false := by
  induction t with
  | zero => simp [counter]
  | succ t ih =>
    dsimp only [counter]
    split
    · exact ⟨by omega,fun _ => ‹_›,ih.2.2⟩
    rename_i h
    refine ⟨by omega,fun x => False.elim (h (ih.2.1 (by omega))),?_⟩
    intro i y
    rcases (Nat.lt_succ_iff.mp y).eq_or_lt with rfl|e
    · exact Bool.eq_false_iff.mpr h
    exact ih.2.2 _ e

theorem counter_mono (halt : ℕ → Bool) : Monotone (counter halt) := by
  apply monotone_nat_of_le_succ
  intro k
  dsimp only [counter]
  split <;> omega

abbrev StopPoint (F : Type) := ℕ × Bunch F × Mem Bool × Mem Bool
namespace March
variable (s : March F) (solve : NR53.Recovery.Book.Solver F)

def pauses (i : ℕ) :=
  decide (s.first < i) && NR15.Flag.Lookahead.stop s.p s.factor s.threshold s.start
    (s.mark solve (i-1)) (s.mark solve i) s.observed

def extent := counter (s.pauses solve) (s.scale.d+1)
def place (i : ℕ) : StopPoint F :=
  (i,(s.trail solve i).1,s.mark solve i,s.mark solve (i-1))
def exit := s.place solve (s.extent solve)

theorem pauses_iff (i : ℕ) : s.pauses solve i = true ↔
    s.first < i ∧ s.score solve i ≤ s.factor * max s.threshold (s.score solve (i-1)) := by
  unfold pauses
  rw [Bool.and_eq_true,decide_eq_true_eq,stop_iff (s.old solve).symm rfl rfl rfl]
  rfl

theorem end_bound : s.extent solve ≤ s.scale.d+1 :=
  (counter_spec _ _).1

theorem early (h : s.extent solve < s.scale.d+1) :
    s.first < s.extent solve ∧
    s.score solve (s.extent solve) ≤ s.factor * max s.threshold (s.score solve (s.extent solve-1)) :=
  (s.pauses_iff solve _).mp ((counter_spec _ _).2.1 h)

theorem complete (c : s.scale.d+1 ≤ s.first) : s.extent solve = s.scale.d+1 := by
  rcases (s.end_bound solve).eq_or_lt with e|e
  · exact e
  have := (s.early solve e).1
  omega

theorem positive : 0 < s.extent solve := by
  by_cases h : s.extent solve < s.scale.d+1
  · have := (s.early solve h).1
    omega
  omega

end March
end NR15.Root.Cargo.Pop
