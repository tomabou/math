import NR15.Flag.PairGrid

/-! Cost of building the matrix from the two families of probes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.PairGrid
open NR53 NR15.Run Finset NR15.Root DNS DNS.Spine Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {ι : Type} {T : ι → ℝ} {i j : ℕ}


variable {a : ι → Input F} {b : ι → Job F} (u : Budget T)
    (h : ∀ i, ((a i).1.1.1.1:ℝ) ≤ T i)

include u h in
theorem group_paid : Paid F a (fun i => group (a i).1) T := by
  have y := (Fixed.var (X:=Input F) (F:=F)).fst.fst.fst
  exact ((y.paid a u).pair (Stack.paid_take a y
    (show Fixed F (fun x : Input F × ℕ => x.1.1.1.2 x.2) by circuit) u h)).pair
      ((Stack.paid_take a y (show Fixed F (fun x : Input F × ℕ => light x.1.1 x.2) by
        unfold light; circuit) u h).pair
        (Stack.paid_take a y (show Fixed F (fun x : Input F × ℕ => darkSide x.1.1 x.2) by
          unfold darkSide light; circuit) u h))

include u in
theorem fill_paid {r c : Group → Ids} {v : ι → Grid F}
    (fr : Fixed F r) (fc : Fixed F c)
    (p : Paid F b v T)
    (m : ∀ i, (Tile.cells (r (b i).2) (c (b i).2):ℝ) ≤ T i) :
    Paid F b (fun i => fill r c (b i) (v i)) T :=
  (Paid.input.pair p).seq (Tile.paid (Fixed.var.fst.snd.seq fr) (Fixed.var.fst.snd.seq fc)
    (show Fixed F (fun x : ((Job F × Grid F) × ℕ) × ℕ =>
      read x.1.1.1.1 x.1.2 x.2) by unfold read light probe; circuit) Fixed.var.snd u m)

variable (s : ∀ i, (Tile.cells (b i).2.1.1 (b i).2.2.2:ℝ) ≤ T i)
    (p : ∀ i, (Tile.cells (b i).2.1.2 (b i).2.2.1:ℝ) ≤ T i)

include u s p in
theorem paid_sheet : Paid F b (sheet ∘ b) T := by
  have z := (show Fixed F (fun _ : Job F => fun _ _ : ℕ => (0:F)) by circuit).paid b u
  have a := fill_paid u Fixed.var.snd.fst Fixed.var.fst.snd z
    (fun i => by rw [Tile.cells,Nat.mul_comm]; exact p i)
  have w := fill_paid u Fixed.var.fst.snd Fixed.var.snd.fst a p
  have y := fill_paid u Fixed.var.snd.snd Fixed.var.fst.fst w
    (fun i => by rw [Tile.cells,Nat.mul_comm]; exact s i)
  exact fill_paid u Fixed.var.fst.fst Fixed.var.snd.snd y s

include u h in
theorem paid_seed
    (s : ∀ i, (Tile.cells (group (a i).1).1.1 (group (a i).1).2.2:ℝ) ≤ T i)
    (p : ∀ i, (Tile.cells (group (a i).1).1.2 (group (a i).1).2.1:ℝ) ≤ T i) :
    Paid F a (seed ∘ a) T := by
  have k := (Paid.input.pair (group_paid u h)).seq (paid_sheet u s p)
  exact (k.pair (Fixed.var.fst.fst.snd.paid a u)).pair
    ((Fixed.var.fst.snd.fst.paid a u).pair (Fixed.var.fst.fst.fst.paid a u))

end NR15.Flag.Ordered.PairGrid

