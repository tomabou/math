import WLMI.SetupHeight.ThreadSyntax
import WLMI.SetupHeight.Wrappers

/-! # The exact probe, delay and alarm boundaries of threaded scalar instructions -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.BodyHeight WLMI.PivotBits.TraceCheck
open Twin (Instruction)
variable {k t U : ℕ} {x : V} {a b : Twin.Tree} {g : Instruction → Twin.Tree}

theorem delay_plain (a : Twin.Tree) (n : ℕ) : plain (delay a n) = plain a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [delay,plain,light,ih,Bool.true_and]

theorem probes_plain (a : Twin.Tree) (U n : ℕ) : plain (probes a U n) = plain a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [probes,probe,delay_plain,plain,light,ih]

theorem compile_plain (h : ∀ o, light o = true → plain (g o) = true) (U : ℕ)
    (ha : plain a = true) : plain (compile g U a) = true := by
  have hf : plain shuffle = true := rfl
  induction a with
  | atom o => simp only [compile,uniform,delay_plain,probes_plain,h o ha]
  | _ =>
    simp only [plain,Bool.and_eq_true] at ha
    simp only [compile,delay_plain,plain,wrap,feed,reorder,hf,Bool.and_eq_true,true_and]
    tauto

theorem delay_ok (h : OK k a x) (n : ℕ) : OK k (delay a n) x := by
  induction n with
  | zero => exact h
  | succ n ih => exact seq (free rfl) ih

theorem delay_out (a : Twin.Tree) (n : ℕ) (x : V) : out (delay a n) x = out a x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [delay,out_seq]; exact ih

theorem probe_ok (h : OK k a x) (U n : ℕ) : OK k (probe a U n) x := by
  apply opt (Setup.safe_alarm h _) (free rfl)
  exact fun _ _ => delay_ok (free rfl) _

theorem probe_out (a : Twin.Tree) (U n : ℕ) (x : V) : out (probe a U n) x = x := by
  unfold probe out
  rw [observe,result_bind,out_delay]
  split
  · rfl
  · exact delay_out _ _ _

theorem uniform_ok (h : OK k a x) (U t : ℕ) : OK k (uniform a U t) x := by
  apply delay_ok
  suffices ∀ n, OK k (probes a U n) x from this _
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    apply seq (probe_ok h U n)
    rw [probe_out]
    exact ih

theorem uniform_out (a : Twin.Tree) (U t : ℕ) (x : V) : out (uniform a U t) x = out a x := by
  rw [uniform,delay_out]
  suffices ∀ n, out (probes a U n) x = out a x from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [probes,out_seq,probe_out,ih]

end WLMI.ThreadBits
end
