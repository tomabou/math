import NR15.Press.Budget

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

abbrev rev (u : Branched.Sheet F) := (normInput u).1
abbrev moves (u : Branched.Sheet F) := number (rev u)
abbrev span (u : Branched.Sheet F) := (rev u).2.1.1

structure Grant (δ : ℝ) (u : Branched.Sheet F) (h n k d : ℕ) (s : ℝ) : Prop where
  old : Supported u
  openTime : Restart.openTime u ≤ s
  compile : Covered (rev u) s
  pos : 0 < h
  width : 0 < span u
  thin : Flip.height (Flip.build (instruction (rev u))) ≤ h*h
  length : h + moves u ≤ k
  pivot : Flag.Panel.fee δ h k (span u) ≤ s
  plan : ∃ U : List (Fin (operand u).2.width), OpenInput (operand u).1 (operand u).2 U ∧
    Canvas.Allowance (operand u) U.length n h d (ceiling u) ∧ Canvas.bill n h U.length ≤ s
  crop : linear (sent u).1 ≤ s
  write : Shell.price (component u) ≤ s

theorem replace (q : 0 < δ) (g : ∀ i, Grant δ (a i) (H i) (N i) (K i) (D i) (T i)) :
    Paid F (fun i => rev (a i)) (fun i => Branched.replace (rev (a i))) T := by
  have p := fun i => (g i).compile
  refine paid_replace _ (fun i => (p i).one) (fun i => (p i).pairs)
    (fun i => (p i).rows) (fun i => (p i).size) ?_
  exact (Flag.Panel.paid_flip q _ H K (fun i => (g i).pos) (fun i => (g i).width)
    (fun i => (g i).old.ready.1.1.2.1) (fun i => (g i).thin) (fun i => (g i).length)).mono
      (fun i => (g i).pivot)


end NR15.Press
