import NR53.FrontSpec
import NR53.ScanIds
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}

variable {V : Type}

def run (s : Ids) (e : V) (f : ℕ → V → V) :=
  scan e (fun i t => f (s.2 i) t) s.1

theorem same_run {e : V} {f g : ℕ → V → V}
    (b : ∀ j < n, ∀ v, f j v = g j v) : scan e f n = scan e g n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [scan,scan,b n (Nat.lt_succ_self _),h (fun j t => b j (by omega))]

theorem run_push (e : V) (f : ℕ → V → V) (s : Ids) (i : ℕ) :
    run (pushId i s) e f = f i (run s e f) := by
  unfold run pushId
  dsimp only
  rw [scan,store_same]
  congr 1
  apply same_run
  intro j hj t
  simp only [store_other _ _ hj.ne]

theorem run_step (e : V) (f : ℕ → V → V) (r : Mem Bool) (n : ℕ) :
    run (enumerate r (n+1)) e f =
      if r n then f n (run (enumerate r n) e f) else run (enumerate r n) e f := by
  change run (if r n then pushId n (enumerate r n) else enumerate r n) e f = _
  split <;> simp [run_push]

theorem agrees {e : V} {f : ℕ → V → V}
    (g : ∀ i < n, r i = false → ∀ t, f i t = t) :
    run (enumerate r n) e f = scan e f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l := ih fun i b => g i (Nat.lt_succ_of_lt b)
    rw [run_step,l,scan]
    cases k : r n with
    | false => simp [g n (Nat.lt_succ_self _) k]
    | true => simp

theorem pay_run {X : Type} {d : ι → X} {s : X → Ids} {e : X → V}
    {f : (X × ℕ) × V → V} (hs : Fixed F s) (he : Fixed F e) (hf : Fixed F f)
    (w : Budget T) (u : ∀ i, ((s (d i)).1:ℝ) ≤ T i) :
    Paid F d (fun i => run (s (d i)) (e (d i)) (fun j v => f ((d i,j),v))) T := by
  let h := Fixed.var (F:=F) (X:=(X × ℕ) × V)
  exact hs.fst.payScan he ((h.fst.fst.pair (((h.fst.fst.seq hs).snd).get h.fst.snd)).pair h.snd
    |>.seq hf) d w u


end NR15.Scan
