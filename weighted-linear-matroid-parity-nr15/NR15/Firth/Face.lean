import NR15.Cone.Lamp
import NR15.Press.Grant
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Branched
open NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Postorder NR53.Postorder.Split
open NR53.Postorder.Split.Pages.Compressed NR53.Phys.Reader.Collect.Balance
open NR53.Phys.Reader.Collect.Splitter (probe_thin)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {a : I → Branched.Sheet F} {m N H D R : I → ℕ} {T : I → ℝ}
  {u : Branched.Sheet F} {n c h k : ℕ} {t : ℝ}
variable {s : ℕ}


abbrev Face (F : Type) := (ℕ × ℕ) × Grid F

theorem paid_front (x : I → Face F) (b : Budget T)
    (e : ∀ i, ((x i).1.1:ℝ) ≤ T i ∧ ((x i).1.2:ℝ) ≤ T i ∧ ((x i).1.1:ℝ)*(x i).1.2 ≤ T i) :
    Paid F x (fun i => Cone.front (x i).1.1 (x i).1.2 (x i).2) T := by
  have k := Fixed.var (F:=F) (X:=Face F)
  have t : Fixed F (fun a : (Face F × ℕ) × ℕ => a.1.1.2 (a.1.2+1) (a.2+1)) := by circuit
  have m : Fixed F (fun a : (Face F × ℕ) × ℕ => a.1.1.2 (a.2+1) (a.1.2+1)) := by circuit
  exact (k.fst.snd.payRect k.fst.fst t x b (fun i => ⟨(e i).2.1,(e i).1,by
    rw [mul_comm];exact (e i).2.2⟩)).pair (k.fst.fst.payRect k.fst.snd m x b e)

theorem paid_mask (u : ∀ i, Press.Covered (Press.rev (a i)) (T i)) :
    Paid F (fun i => Restart.limited (a i)) (fun i => bits (realSwitch (a i).2.1)) T := by
  have y := Paid.input (F:=F) (a:=fun i => Restart.limited (a i)) (T:=T)
  have t := y.snd.fst
  have k := t.fst.pair (t.snd.fst.pair (t.snd.snd.fst.pair
    (t.snd.snd.snd.fst.pair t.snd.snd.fst.snd)))
  exact k.seq (paid_bits F _ (fun i => (u i).one) (fun i => (u i).pairs)
    (fun i => (u i).rows) (fun i => (u i).size))


end NR15.Firth
