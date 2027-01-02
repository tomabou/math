import NR53.RescanObserve
import NR53.RescanNext
import NR53.RescanMask

/-! Scalar tests and one array scan suffice to form the corrected mark mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : I → Settings} {s : I → State F} {b : I → Readout F} {T : I → ℝ}

theorem pay_paint (u : Budget T) (l : ∀ i, ((a i).1.2:ℝ) ≤ T i)
    (s : I → State F) :
    Paid F (fun i => (a i,s i)) (fun i => paint (a i) (s i)) T := by
  have t := Fixed.var (F:=F) (X:=Data F)
  have z := Fixed.var (F:=F) (X:=Data F × ℕ)
  have b := z.fst.fst.snd.snd
  have g := (b.snd.get z.snd).branch (z.fst.snd.fst.fst.get z.snd) (b.fst.get z.snd)
  exact t.fst.fst.snd.payTab (.bit false) g _ u l

theorem pay_observe (u : Budget T) (l : ∀ i, ((a i).1.2:ℝ) ≤ T i)
    (s : I → State F) :
    Paid F (fun i => (a i,s i)) (fun i => observeNow (a i) (s i)) T := by
  have t := Paid.input (F:=F) (a:=fun i => (a i,s i)) (T:=T)
  have z := t.fst
  have f := (z.fst.snd.pair (t.snd.fst.fst.pair z.snd.snd)).seq
    (pay_mismatch (fun i => (a i).1.2) (fun i => (s i).1.1) (fun i => (a i).2.2.1)
      (fun i => (a i).2.2.2) u l)
  have b := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  exact (z.snd.fst.pair f).thenFixed
    (((b.fst.fst.seq (fixed_power 5)).leN b.fst.snd).both
      ((b.fst.fst.seq (fixed_power 8)).leN b.snd)) u

theorem pay_fresh (u : Budget T) (l : ∀ i, ((a i).1.2:ℝ) ≤ T i)
    (s : I → State F) :
    Paid F (fun i => (a i,s i)) (fun i => fresh (a i) (s i)) T := by
  have x := (Paid.input (F:=F) (a:=fun i => (a i,s i)) (T:=T)).fst.snd.snd.fst
  have z := Fixed.var (F:=F) (X:=Bool × Mem Bool × Mem Bool)
  exact ((pay_observe u l s).pair ((pay_paint u l s).pair x)).thenFixed
    (z.fst.branch z.snd.fst z.snd.snd) u

end NR53.Branched.Rescan
