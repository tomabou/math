import NR15.Flag.CopperMetal
/-! The cost is linear in the data and the two selected rectangles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered NR15.Root.DNS


def small (v : Bar F) := Tile.cells (cast v).2.2.2 (cast v).2.1.1
def large (v : Bar F) := Tile.cells (cast v).2.2.1 (cast v).2.1.2
abbrev Pieces (F : Type) := PairGrid.Readings F × Mem F × Mem F
def pieces (v : Bar F) : Pieces F := (rows v,trial v,raw v)

variable {v : ι → Bar F} (b : Budget T)
    (w : ∀ i, ((list (v i)).1:ℝ) ≤ T i)
    (s : ∀ i, (small (v i):ℝ) ≤ T i)
    (l₀ : ∀ i, (large (v i):ℝ) ≤ T i)
include b w
theorem paid_project : Paid F v (project ∘ v) T :=
  Torch.pay_emit (a₀:=fun _ => id) (w:=fun _ => id)
    (show Fixed F (list (F:=F)) by circuit) Fixed.var.snd Fixed.var.snd
    (show Fixed F (fun _ : Bar F => fun _ : ℕ => (0:ℕ)) by circuit) b w

theorem paid_trial : Paid F v (trial ∘ v) T :=
  Torch.pay_emit (a₀:=fun _ => id) (w:=trialAt)
    (show Fixed F (list (F:=F)) by circuit) Fixed.var.snd
    (show Fixed F (fun z : Bar F × ℕ => trialAt z.1 z.2) by circuit)
    (show Fixed F (fun _ : Bar F => fun _ : ℕ => (0:F)) by circuit) b w

theorem paid_raw : Paid F v (raw ∘ v) T :=
  Torch.pay_emit (a₀:=fun _ => id) (w:=rawAt)
    (show Fixed F (list (F:=F)) by circuit) Fixed.var.snd
    (show Fixed F (fun z : Bar F × ℕ => rawAt z.1 z.2) by circuit)
    (show Fixed F (fun _ : Bar F => fun _ : ℕ => (0:F)) by circuit) b w

theorem paid_cast : Paid F v (cast ∘ v) T := by
  have p : Fixed F (fun z : Bar F =>
    ((desk z,z.1.2.2,z.2.1,z.2.1) : PairGrid.Input F)) := by circuit
  exact Paid.input.pair ((p.paid v b).seq (PairGrid.group_paid b w))

include l₀ s
theorem paid_pieces : Paid F v (pieces ∘ v) T := by
  have p := paid_cast b w
  have e : Fixed F (fun z : (Cast F × ℕ) × ℕ => value z.1.1.1 z.1.2 z.2) := by circuit
  have u : Fixed F (fun _ : Cast F => fun _ _ : ℕ => (0:F)) := by circuit
  have q : Paid F v (dark ∘ cast ∘ v) T :=
    p.seq (Tile.paid Fixed.var.snd.snd.snd Fixed.var.snd.fst.fst e u b s)
  have r : Paid F v (pale ∘ cast ∘ v) T :=
    p.seq (Tile.paid Fixed.var.snd.snd.fst Fixed.var.snd.fst.snd e u b l₀)
  exact ((paid_project b w).pair (q.pair r)).pair ((paid_trial b w).pair (paid_raw b w))

end NR15.Flag.Aux.Copper
