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


theorem paced_tick (a : ι → March F) (k : ι → ℕ) (dt : 0 < δ)
    (v : ∀ i, (a i).Cleared δ solver C (T i)) (sz : ∀ i, k i < (a i).scale.d+1) :
    Paced F (fun i => (a i,(a i).point solver (k i)))
      (fun i => (a i).point solver (k i+1)) T (fun i => logFactor (a i).scale.N) := by
  let x : ι → Desk F := fun i => (a i,(a i).point solver (k i))
  let Q := fun i => logFactor (a i).scale.N
  have b : Budget T := fun i => (v i).bound.1
  refine Paced.split b ((paid_hold x b (fun i => (v i).bound.2)).paced Q) ?_ ?_
  · refine Paced.input.snd.congr ?_
    rintro ⟨i,h⟩
    change (a i).point solver (k i) = (a i).point solver (k i+1)
    change (a i).pauses solver (counter ((a i).pauses solver) (k i)) = true at h
    unfold point
    dsimp only [counter]
    rw [ite_eq_left h]
  exact paced_turn (ι:={i // hold (x i) ≠ true}) (T:=fun i => T i.val) (fun i => a i.val) (fun i => k i.val) dt
    (fun i => v i.val) (fun i => sz i.val) (fun i => i.property)

theorem start_fixed : Fixed F (fun x : March F => ((0:ℕ),x.initial,x.start,x.start)) := by
  circuit

theorem steps_fixed : Fixed F (fun x : March F => x.scale.d+1) := by
  dsimp only [scale,Pitch.ofKey]
  circuit

theorem paced_exit (a : ι → March F) (dt : 0 < δ)
    (v : ∀ i, (a i).Cleared δ solver C (T i)) (d : ℕ)
    (size : ∀ i, (a i).scale.d ≤ d) :
    Paced F a (fun i => (a i).exit solver) T (fun i => logFactor (a i).scale.N) := by
  let h := fun i => (a i).scale.d+1
  let Q := fun i => logFactor (a i).scale.N
  have b : Budget T := fun i => (v i).bound.1
  refine Paced.amortized (n:=h) (s:=fun i => (a i).point solver) (U:=fun i _ => T i)
    b (fun i _ _ => b i) (d+1) ?_ ((steps_fixed.paid a b).paced Q)
    ((start_fixed.paid a b).paced Q) ?_
  · intro i
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ (size i)))
      (le_trans (by norm_num : (0:ℝ) ≤ 1) (b i))
  have g : Fixed F (fun x : (March F × ℕ) × StopPoint F => (x.1.1,x.2)) := by circuit
  exact ((g.paid _ (fun i : NR53.Tick h => b i.1)).paced _).seq
    (paced_tick (fun i : NR53.Tick h => a i.1) (fun i : NR53.Tick h => i.2.val) dt
      (fun i => v i.1) (fun i => i.2.isLt))

end March
end NR15.Root.Cargo.Pop
