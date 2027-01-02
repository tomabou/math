import NR15.Press.Exchange

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Ordinary NR53.Phys.Reader NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k t h n l c m d : ℕ} {δ : ℝ}
  {y : Revision F} {u : Branched.Sheet F} {a : ι → Branched.Sheet F}
variable {H N K D : ι → ℕ}
  {U : List (Fin (operand u).2.width)}

open NR53.Phys.Uncut
set_option maxHeartbeats 1400000 in
theorem snapshot (q : 0 < δ) (g : ∀ i, Grant δ (a i) (H i) (N i) (K i) (D i) (T i)) :
    Paced F (fun i => limited (a i)) (fun i => reduced (resume (a i)).1) T
      (fun i => readFactor (a i)) := by
  have r := Shell.pay_root (z:=fun i => component (a i)) (fun i => (g i).old.valid)
  exact ((NR15.Press.pack q g).paced _).seq (r.mono (fun i => (g i).write))


end NR15.Press
