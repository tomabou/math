import GMP.Strict.Block
import GMP.Strict.Scan

/-!
# The guarded scan in its actual physical execution

A row of the input has four endpoint slots. Each read executes a
length load, a binding, a comparison, a guard and the actual load.
The traversal only requires a valid size. No layout of the following
code is used.
-/

namespace GMP.Execution.Strict

open List GMP.Screen

variable {r : Rest}

private theorem visit (r : Rest) (i : ℕ) (x : Screen.State)
    (size : x.1.1.2.size = 4*x.1.2) (active : i < x.1.2) :
    Seen (dispatch reader r) (i,x) block := by
  unfold dispatch
  apply Seen.next
  apply Seen.next
  let y := (x.1.2-(i+1),x)
  have bound : 4*y.1+3 < x.1.1.2.size := by dsimp [y]; omega
  have one : Seen (.bind (.input request reader) r) y block := by
    apply Seen.start r direct_reader
    change block <+ (reader.protect.eval (x.1.1.2,y.1)).2
    rw [reader_events _ _ bound]
  exact one

private theorem visits (old : Screen.step = dispatch Screen.labels r)
    (k i : ℕ) (x : Screen.State) (size : x.1.1.2.size = 4*x.1.2) (left : x.1.2 = i+k)
    (z : Log Screen.State)
    (run : Physical.repeatFrom (dispatch reader r).explicit.Safe k i x z) :
    blocks k <+ z.2 := by
  induction k generalizing i x z with
  | zero => exact nil_sublist _
  | succ k ih =>
    rw [Physical.repeatFrom] at run
    obtain ⟨a,ha,b,hb,rfl⟩ := run
    have same : a.1.1 = x.1 := (congrArg Prod.fst (result ha)).trans (unchanged old i x)
    have now := visit r i x size (by omega) a ha
    have later := ih (i+1) a.1 (by rw [same]; exact size) (by rw [same];omega) b hb
    exact (now.append (later.cons .arithmetic)).cons .guard

private theorem sweep (old : Screen.step = dispatch Screen.labels r) (x : Screen.Context)
    (size : x.1.2.size = 4*x.2) :
    Seen (.pipe beginWork (.loop (.snd (.fst .arg)) (dispatch reader r))) x (blocks x.2) := by
  apply Seen.last
  intro z run
  rw [Code.explicit,Code.Safe,ReadView.run,ReadView.run,ReadView.run,begins] at run
  exact visits old x.2 0 (beginWork.eval x).1 (by rw [begins]; exact size)
    (by rw [begins,zero_add]) z run

theorem seen (old : Screen.step = dispatch Screen.labels r)
    (t : Tail) {n m : ℕ} {a : Array ℕ} (size : a.size = 4*m) :
    Seen (source r t) (n,a) (blocks m) := by
  unfold source firstScan assembly
  apply Seen.first
  apply Seen.next
  apply Seen.post
  have num : (countPairs.eval (n,a)).1 = m := by
    change a.size/4 = m
    rw [size,Nat.mul_div_cancel_left m (by decide : 0 < 4)]
  rw [num]
  exact sweep old ((n,a),m) size

theorem paid (old : Screen.step = dispatch Screen.labels r)
    (t : Tail) {n m : ℕ} {a : Array ℕ} (size : a.size = 4*m)
    {z : Log (Array Bool)} (run : (source r t).explicit.Safe (n,a) z) :
    blocks m <+ z.2 ∧ 8*m ≤ z.2.count .load := by
  have h := seen old t size z run
  exact ⟨h,(measure m).2.symm.trans_le (h.count_le .load)⟩

end GMP.Execution.Strict
