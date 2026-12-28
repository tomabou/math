import GMP.Compact.Return

/-!
# Allowing an input-dependent number of trial masks

After simplification there are k surviving pairs. The program divides
N + M + 1 by four exactly k - L times, with truncated subtraction.
It never forms the power used in the mathematical test. Every index in
this test is bounded by the original input size or a fixed literal.
-/

namespace GMP.Adaptive

open Execution Screen

abbrev Context := ℕ × Compact.Saved

def shrink : P (ℕ × ℕ × ℕ) (ℕ × ℕ) :=
  .bind (.idx .div (.snd (.snd .arg)) (number 4))
    (.value (.split (.comp .snd .fst) .arg))

def positive : P (ℕ × ℕ) Bool :=
  .pipe (.loop (.fst .arg) shrink) (.observe (.idx .lt (number 0) (.snd .arg)))

def volume : T Context ℕ :=
  .bind (.size (.fst (.snd .arg))) <|
  .bind (.idx .add (.fst (.fst .arg)) (.snd .arg)) <|
  .idx .add (.snd .arg) (number 1)

def difference (L : ℕ) : T Context ℕ :=
  .bind (.input (.snd (.snd .arg)) pairs)
    (.idx .sub (.snd .arg) (number L))

def test (L : ℕ) : P Context (Compact.Saved × Bool) :=
  .bind volume <| .bind (.input (.fst .arg) (difference L)) <|
  .input (.comp .assoc (.split .snd .swap)) (.frame positive)

theorem prefix_run (d s j : ℕ) :
    Cost.loop j (fun i z => run shrink (i,z)) (d,s) = ((d,s/4^j),4*j+1) := by
  have step (i x y : ℕ) : run shrink (i,x,y) = ((x,y/4),2) := rfl
  induction j with
  | zero => simp [Cost.loop,Cost.loopFrom]
  | succ j ih =>
    rw [Cost.loop_succ,ih]
    simp only [step,Nat.div_div_eq_div_mul,pow_succ,Prod.mk.injEq,true_and]
    omega

theorem prefix_le (d s j : ℕ) :
    (Cost.loop j (fun i z => run shrink (i,z)) (d,s)).1.2 ≤ s := by
  rw [prefix_run]
  exact Nat.div_le_self _ _

theorem positive_run (d s : ℕ) :
    run positive (d,s) = (decide (4^d ≤ s),4*d+3) := by
  have gt (x : ℕ) : val (.idx .lt (number 0) (.snd .arg)) (d,x) =
      (decide (0 < x),1) := rfl
  have pos : 0 < (4:ℕ)^d := by positivity
  have cmp : 0 < s/4^d ↔ 4^d ≤ s := by
    rw [Nat.lt_div_iff_mul_lt pos]
    simp
    omega
  simp only [positive,run_pipe,run_loop,run_observe,ReadView.run,Cost.bind,prefix_run,gt,cmp]

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

def saved : Context := (n,Compact.packed G)

theorem measure : val volume (saved G) = (n+m+1,5) := by
  change (n+(Compact.packed G).1.size+1,5) = _
  rw [(Compact.packed_spec G).size]

theorem count (L : ℕ) : val (difference L) (saved G) = (G.retained.card-L,5) := by
  simp only [difference,val_bind,val_input,ReadView.run,saved,pairs_run,
    (Compact.packed_spec G).graph,Reduction.ArrayCode.numPairs_encode]
  rfl

def allowed (L : ℕ) : Bool := decide (4^(G.retained.card-L) ≤ n+m+1)

theorem test_run (L : ℕ) :
    run (test L) (saved G) = ((Compact.packed G,allowed G L),4*(G.retained.card-L)+15) := by
  simp only [test,run_bind,measure,val_input,run_input,run_frame,ReadView.run,Cost.bind,
    Transfer.run,count,positive_run]
  exact Prod.ext rfl (by dsimp only; omega)

end GMP.Adaptive
