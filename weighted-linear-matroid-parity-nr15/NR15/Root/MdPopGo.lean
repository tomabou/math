import NR15.Root.MdPopLed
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


def Cleared (s : March F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F) (C : ℕ)
    (t : ℝ) := ∀ k < s.extent solver, ∃ u, Ready (s.order solver k) δ solver C u ∧ u ≤ t

theorem Cleared.bound (v : s.Cleared δ solver C t) : 1 ≤ t ∧ (s.p:ℝ) ≤ t := by
  obtain ⟨u,q,c⟩ := v _ (s.positive solver)
  obtain ⟨_,h,e⟩ := q.funds
  exact ⟨h.budget.trans (e.trans c),h.amount.trans (e.trans c)⟩

def point (s : March F) (solver : NR53.Recovery.Book.Solver F) (k : ℕ) :=
  s.place solver (counter (s.pauses solver) k)

theorem turn (j : ℕ) (h : j < s.scale.d+1)
    (q : hold (s,s.point solver j) ≠ true) :
    counter (s.pauses solver) j < s.extent solver ∧
    s.point solver (j+1) =
      advance (s.point solver j,announced (load (deskAt (s,s.point solver j))) solver) := by
  change s.pauses solver (counter (s.pauses solver) j) ≠ true at q
  have e : counter (s.pauses solver) (j+1) = counter (s.pauses solver) j+1 := by
    dsimp only [counter]
    rw [ite_eq_right q]
  refine ⟨?_,?_⟩
  · apply (show _ < counter (s.pauses solver) (j+1) by rw [e];exact Nat.lt_succ_self _).trans_le
    exact counter_mono _ h
  unfold point
  rw [e]
  rfl

theorem paced_turn (a : ι → March F) (k : ι → ℕ) (dt : 0 < δ)
    (v : ∀ i, (a i).Cleared δ solver C (T i)) (sz : ∀ i, k i < (a i).scale.d+1)
    (q : ∀ i, hold (a i,(a i).point solver (k i)) ≠ true) :
    Paced F (fun i => (a i,(a i).point solver (k i)))
      (fun i => (a i).point solver (k i+1)) T (fun i => logFactor (a i).scale.N) := by
  let x : ι → Desk F := fun i => (a i,(a i).point solver (k i))
  let Q := fun i => logFactor (a i).scale.N
  have b : Budget T := fun i => (v i).bound.1
  choose u run cmp using fun i => v i _ (turn _ (sz i) (q i)).1
  have l : Paced F x (fun i => announced (load (deskAt (x i))) solver) T Q :=
    ((fixed_desk.paid x b).paced Q).seq ((paced_pass (fun i => deskAt (x i)) dt run).mono cmp)
  have p := (Paced.input (F:=F) (a:=x) (T:=T) (Q:=Q)).snd
  exact ((p.pair l).thenFixed fixed_advance b).congr (fun i => (turn _ (sz i) (q i)).2.symm)

end March
end NR15.Root.Cargo.Pop
