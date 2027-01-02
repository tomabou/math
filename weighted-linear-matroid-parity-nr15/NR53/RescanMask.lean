import NR53.RescanState

/-! The two stopping tests on weighted masks are linear scans. The visibility mask is read at each index independently. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}

open Elim
variable {T : I → ℝ}

theorem pay_card (n : I → ℕ) (x : I → Mem Bool) (b : Budget T)
    (l : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => (n i,x i)) (fun i => (chosen (n i) (x i)).card) T := by
  let W := ℕ × Mem Bool
  have a := Fixed.var (F := F) (X := W)
  have t := Fixed.var (F := F) (X := W × ℕ)
  apply (a.fst.sumN (t.fst.snd.get t.snd).ofBool _ b l).congr
  intro i
  rw [← ind_card,totalN]
  apply sum_congr rfl
  intro j _
  dsimp only
  by_cases e : x i j.val <;> simp [ind,e]

theorem pay_mismatch (n : I → ℕ) (x y z : I → Mem Bool) (b : Budget T)
    (l : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => (n i,x i,y i,z i))
      (fun i => mismatch (chosen (n i) (x i)) (chosen (n i) (y i)) (chosen (n i) (z i))) T := by
  let W := ℕ × Mem Bool × Mem Bool × Mem Bool
  have a := Fixed.var (F := F) (X := W)
  have t := Fixed.var (F := F) (X := W × ℕ)
  have m := t.fst.snd
  have q := ((m.fst.get t.snd).xor (m.snd.fst.get t.snd)).both (m.snd.snd.get t.snd)
  apply (a.fst.sumN q.ofBool _ b l).congr
  intro i
  rw [mismatch,← card_diff,← ind_card,totalN]
  apply sum_congr rfl
  intro j _
  dsimp only
  by_cases r : x i j.val <;> by_cases s : y i j.val <;> by_cases u : z i j.val <;>
    simp [ind,mem_symmDiff,r,s,u]

end NR53.Branched.Rescan
