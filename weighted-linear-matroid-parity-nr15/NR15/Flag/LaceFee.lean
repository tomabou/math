import NR15.Flag.Lace
/-! Cost of loading sparse instructions, returning target cells
and overwriting only the selected probe rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}


theorem pay_setup {V : ι → Page F} (b : Budget T)
    (e : ∀ i, ((cols (V i).1.1.1).1:ℝ)*(V i).1.2.1.1 ≤ T i) :
    Paid F V (setup ∘ V) T := by
  let x := Fixed.var (F:=F) (X:=Page F)
  refine Tile.paid x.fst.fst.fst.fst.snd x.fst.snd.fst
    (show Fixed F (fun v : (Page F × ℕ) × ℕ => cell v.1.1 v.1.2 v.2) by circuit)
    x.snd.snd b ?_
  intro i
  rw [Tile.cells,Nat.cast_mul]
  exact e i

theorem pay_merged {V : ι → Pair F} (b : Budget T)
    (e : ∀ i, ((cols (V i).1.1.1.1).1:ℝ)*(rows (V i).1.1.1.1).1 ≤ T i) :
    Paid F V (merged ∘ V) T := by
  let x := Fixed.var (F:=F) (X:=Pair F)
  let y := x.fst.fst.fst.fst.fst
  refine Tile.paid y.snd y.fst
    (show Fixed F (fun v : (Pair F × ℕ) × ℕ => v.1.1.1.2.1 v.1.2 v.2) by circuit)
    x.snd b ?_
  intro i
  rw [Tile.cells,Nat.cast_mul]
  exact e i

theorem pay_reset {V : ι → Pair F} (b : Budget T)
    (e : ∀ i, ((cols (V i).1.1.1.1).1:ℝ) ≤ T i) :
    Paid F V (fun i => reset (V i).1 (V i).2) T := by
  let x := Fixed.var (F:=F) (X:=Pair F)
  let y := x.fst.fst.fst.fst
  exact pay_scatter y.fst.snd.fst
    (show Fixed F (fun v : Pair F × ℕ => (cols v.1.1.1.1.1).2 v.2) by circuit)
    (show Fixed F (fun v : Pair F × ℕ => v.1.2 ((cols v.1.1.1.1.1).2 v.2)) by circuit)
    y.snd.snd b e

end NR15.Flag.Aux.Lace

