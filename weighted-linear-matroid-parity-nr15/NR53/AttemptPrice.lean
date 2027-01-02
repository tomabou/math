import NR53.Flush
import NR53.PairTryCost

/-! The visible state carries the actual materialized base as well
as its membership masks and the current (partly pending) solution. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}
variable {P H r j : I → ℕ} {x : I → Input F} {d : I → Batch F}

def visible (x : Input F) (d : Batch F) :=
  (d,Swap.data x (saved d))

def workUnit (r P : ℕ) : ℝ := ((2*P:ℕ):ℝ)*r

theorem work_cover {r P : ℕ} (p : 0 < P) : (r:ℝ) ≤ workUnit r P :=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ 2*P by omega))

theorem paid_attempt (x : I → Input F) (H j : I → ℕ) (d : I → Batch F) (P : I → ℕ)
    (pos : ∀ i, 0 < (x i).rows) (hp : ∀ i, 0 < P i) (short : ∀ i, pending (d i) < 2*P i)
    (le : ∀ i, workUnit (x i).rows (P i) ≤ T i) :
    Paid F (fun i => ((x i).rows,H i,j i,visible (x i) (d i)))
      (fun i => visible (x i) (attempt (x i).rows (H i) (d i) (j i))) T := by
  have rl := fun i => (work_cover (r := (x i).rows) (hp i)).trans (le i)
  have h := (Budget.of_nat pos).grow rl
  let a := fun i => ((x i).rows,H i,j i,visible (x i) (d i))
  have t := Paid.input (F := F) (T := T) (a := a)
  have y := t.snd.snd.snd
  have g := (t.fst.pair (y.fst.snd.snd.pair t.snd.snd.fst)).seq
    (paid_test _ _ _ pos rl (fun i =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (short i)) (Nat.cast_nonneg _)).trans (le i)))
  have v := Fixed.var (F := F) (X := ℕ × Batch F × Local F)
  have z := v.snd.fst
  have w := v.snd.snd
  have u := Fixed.by_test (z.snd.snd.snd.snd.fst.lt w.snd.snd.fst) (.num 1) (.num 0)
  have e := (z.fst.inc u).pair (z.snd.fst.pair w)
  have b := (t.snd.fst.pair (y.fst.pair g)).thenFixed (Fixed.by_test (z.fst.lt v.fst) e z) h
  apply (b.pair y.snd).congr
  intro i
  change (attempt (x i).rows (H i) (d i) (j i),Swap.data (x i) (saved (d i))) = _
  unfold visible attempt
  split <;> rfl

theorem paid_fresh (x : I → Input F) (u : I → Answer) (m : I → ℕ)
    (h : Budget T) (le : ∀ i, ((x i).rows:ℝ) ≤ T i) :
    Paid F (fun i => ((x i).rows,(x i).pairs,u i,Swap.data (x i) (u i),m i))
      (fun i => visible (x i) (freshBatch (x i) (u i) (m i))) T := by
  have t := Paid.input (F := F) (T := T)
    (a := fun i => ((x i).rows,(x i).pairs,u i,Swap.data (x i) (u i),m i))
  have d := t.snd.snd
  have c := (t.fst.pair (t.snd.fst.pair d.snd.fst)).seq (paid_reset _ _ _ _ h le)
  exact (d.snd.snd.pair (d.fst.pair (d.fst.pair c))).pair d.snd.fst

end NR53.Ordinary.Greedy
