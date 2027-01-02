import NR15.Jet.Finish
import NR15.Bay.Mooring
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}

open NR15.Root.High.Logbook

theorem stripe_room_of {n d h N : ℕ} (g : 8*d+5 ≤ h*h) (q : 13*(n+1) ≤ N) :
    (d+1)*(n+1) ≤ Bar.charge N h 0 := by
  rw [Bar.charge,mul_comm]
  exact (Nat.mul_le_mul (show n+1 ≤ 100000*N by omega)
    (show d+1 ≤ h*h+0+1 by omega)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))

theorem stripe_room (x : Attempt F c) :
    ((rank₁ x+1 : ℕ):ℝ) * ((wide₁ x + 1:ℕ):ℝ) ≤ readPrice x := by
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (stripe_room_of (Bay.room x).rank (Bay.room x).wide)

abbrev WindowIn (F : Type) := ℕ × ℕ × Grid F × Mem F
variable {U : I → Grid F}

theorem paint_view (d : Paid F a (fun i => rank₁ (X i)) T)
    (n₀ : Paid F a (fun i => wide₁ (X i)) T)
    (u₀ : Paid F a U T) (e : Paid F a (fun i => (A i).pack.2.2) T)
    (b : Budget T) (w : ∀ i, readPrice (X i) ≤ T i) :
    Paid F a (fun i => (A i).canvas (U i)) T := by
  have r : Fixed F (fun z : (WindowIn F × ℕ) × ℕ =>
      stripe (fun i j => z.1.1.2.2.1 (i-1) (j-1)) z.1.1.2.2.2 z.1.2 z.2) := by
    unfold stripe;simp_rw [ite_and];circuit
  have g := Fixed.var (F:=F) (X:=WindowIn F)
  exact (d.pair (n₀.pair (u₀.pair e))).seq
    ((g.fst.inc (.num 1)).payRect (g.snd.fst.inc (.num 1)) r _ b (fun i =>
      box_le (Nat.succ_pos _) (Nat.succ_pos _) le_rfl le_rfl
        ((stripe_room (X i)).trans (w i))))


end NR15.Jet
