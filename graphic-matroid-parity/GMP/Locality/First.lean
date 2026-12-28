import GMP.Screen.Verify

/-!
# Unconditional load count for the executable first scan

Each iteration of the scan starts its offer by reading the four
original endpoints. We identify these subcomputations in their
actual order, before any continuation is chosen. Nothing about the
continuation, including its layout or behavior, is required.
-/

namespace GMP.Execution.Locality.First

open List GMP.Screen

variable {X Y : Type}

/-- The exact scalar trace of calculating a pair index and loading
the two consecutive endpoint pairs. -/
theorem block (a : Array ℕ) (i : ℕ) :
    (labels.eval (a,i)).2 =
      [.arithmetic,.assign,
       .load,.assign,.arithmetic,.assign,.load,.assign,.assign,
       .arithmetic,.assign,
       .load,.assign,.arithmetic,.assign,.load,.assign,.assign] := rfl

/-- Labels are offered in reverse order. -/
def pass (a : Array ℕ) : ℕ → List Event
  | 0 => []
  | i+1 => (labels.eval (a,i)).2 ++ pass a i

theorem loads (a : Array ℕ) (m : ℕ) : (pass a m).count .load = 4*m := by
  induction m with
  | zero => rfl
  | succ m h =>
    rw [pass,List.count_append,block,h]
    change 4 + 4*m = _
    omega

theorem first {u : List Event} {b : Log X} {k : X → Log Y} (h : u <+ b.2) :
    u <+ (Execution.join b k).2 :=
  sublist_append_of_sublist_left h

theorem last {u : List Event} {b : Log X} {k : X → Log Y} (h : u <+ (k b.1).2) :
    u <+ (Execution.join b k).2 :=
  sublist_append_of_sublist_right (h.cons .assign)

private theorem offered {E : Type} (v : V E (Array ℕ)) (x : ℕ × E × Greedy.Working) :
    (labels.eval (v.run x.2.1,x.1)).2 <+ ((offer v).eval x).2 := by
  rw [offer,Code.eval]
  apply first
  exact .refl _

private theorem step_reads (i : ℕ) (w : Screen.State) :
    (labels.eval (w.1.1.2,w.1.2-(i+1))).2 <+ (Screen.step.eval (i,w)).2 := by
  have h := offered (E := Screen.Context) (.snd (.fst .arg)) (w.1.2-(i+1),w)
  exact (((h.cons .assign).cons .arithmetic).cons .assign).cons .arithmetic

private theorem kept {p : P (ℕ × Screen.State) Screen.State}
    (h : ∀ i w, (Screen.run p (i,w)).1.1 = w.1) :
    ∀ i w, (p.eval (i,w)).1.1 = w.1 := h

private theorem step_keeps (i : ℕ) (w : Screen.State) :
    (Screen.run Screen.step (i,w)).1.1 = w.1 := by
  rw [step_run]

private theorem visits {f : ℕ × Screen.State → Log Screen.State}
    (keep : ∀ i w, (f (i,w)).1.1 = w.1)
    (seen : ∀ i (w : Screen.State),
      (labels.eval (w.1.1.2,w.1.2-(i+1))).2 <+ (f (i,w)).2)
    (k i : ℕ) (w : Screen.State) (size : w.1.2 = i+k) :
    pass w.1.1.2 k <+ (repeatFrom f k i w).2 := by
  induction k generalizing i w with
  | zero => exact nil_sublist _
  | succ k ih =>
    have before := seen i w
    rw [show w.1.2-(i+1) = k by omega] at before
    have after := ih (i+1) (f (i,w)).1 (by rw [keep]; omega)
    rw [keep] at after
    rw [pass,repeatFrom]
    exact (before.append (after.cons .arithmetic)).cons .guard

private theorem initialized (x : Screen.Context) :
    pass x.1.2 x.2 <+ (sweep.eval x).2 := by
  let n : V Screen.Context ℕ := .fst (.fst .arg)
  let m : V Screen.Context ℕ := .snd .arg
  let w := ((Screen.start n m).eval x).1
  have same : w.1 = x := congrArg (fun z => z.1.1) (start_run n m x)
  have read := visits (f := Screen.step.eval) (kept (p := Screen.step) step_keeps)
    step_reads w.1.2 0 w (Nat.zero_add _).symm
  rw [sweep,Code.eval]
  apply last
  rw [Code.eval]
  have eq : w.1.2 = x.2 := congrArg Prod.snd same
  have arr : w.1.1.2 = x.1.2 := congrArg (fun c : Screen.Context => c.1.2) same
  rw [← eq,← arr]
  exact read

theorem scan_reads (x : GMP.Input) : pass x.2 (x.2.size / 4) <+ (scan.eval x).2 := by
  rw [scan,Code.eval]
  apply last
  rw [Code.eval]
  exact initialized (x,x.2.size/4)

theorem front_reads (x : GMP.Input) : pass x.2 (x.2.size / 4) <+ (front.eval x).2 := by
  rw [front,Code.eval]
  exact first (scan_reads x)

theorem compiled (p : GraphicCode) (x : GMP.Input) :
    pass x.2 (x.2.size / 4) <+ ((Screen.compile p).eval x).2 := by
  rw [Screen.compile,Code.eval]
  exact first (front_reads x)

/-- A lower bound on the actual number of scalar loads for all valid
inputs, even if the graph contains loops or repeated labels. -/
theorem mandatory (p : GraphicCode) {n m : ℕ} {a : Array ℕ}
    (valid : Endpoints.Valid n m a) {z : Log (Array Bool)}
    (run : (Screen.compile p).Executes (n,a) z) : 4*m ≤ z.2.count .load := by
  have r := compiled p (n,a)
  rw [((Screen.compile p).executes_iff _ _).mp run] at r
  have h := r.count_le .load
  simpa only [loads,valid.1,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using h

end GMP.Execution.Locality.First
