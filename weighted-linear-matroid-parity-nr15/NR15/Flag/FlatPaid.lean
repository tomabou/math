import NR15.Flag.Flatten

/-! Two nested scans cost one pass through the keys and one through
their concatenated bodies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical.Flatten
open NR53 NR15.Run NR15.Root.DNS Finset
open scoped Classical
variable {F X Y I : Type} [Field F] [DecidableEq F]
    {ι : Type} {a : ι → X} {T : ι → ℝ}
    {c : X → Ids} {d : X × ℕ → ℕ} {z : X → Y}
    {e : (X × ℕ) × ℕ → ℕ} {v : (X × ℕ) × ℕ → Y}
    {x : X} {i j p q n : ℕ}


variable (fc : Fixed F c) (fd : Fixed F d) (fz : Fixed F z)
    (fe : Fixed F e) (fv : Fixed F v)

include fc fd fe fv in
theorem install_paid :
    Quick F (fun y : (X × ℕ) × Table Y => d (key c y.1.1 y.1.2)) (install c d e v) := by
  let u := fun y : (X × ℕ) × Table Y => key c y.1.1 y.1.2
  have r : Fixed F u := Fixed.var.fst.fst.pair ((Fixed.var.fst.fst.seq fc).snd.get Fixed.var.fst.snd)
  let l := fun y : (X × ℕ) × Table Y => d (u y)
  have p : Fixed F (fun y : (((X × ℕ) × Table Y) × ℕ) × Table Y => (u y.1.1,y.1.2)) :=
    (Fixed.var.fst.fst.seq r).pair Fixed.var.fst.snd
  have b := Fixed.var (F:=F) (X:=(((X × ℕ) × Table Y) × ℕ) × Table Y)
  have w := (b.snd.pair ((p.seq fe).pair (p.seq fv))).seq
    (show Fixed F (fun y : Table Y × ℕ × Y => write y.1 y.2.1 y.2.2) by
      unfold write Stack.push; circuit)
  exact payScan (r.seq fd) Fixed.var.snd w (Quick.unit l) (fun _ =>
    le_add_of_nonneg_right zero_le_one)

include fc fd fz fe fv in
theorem paid (t : Budget T)
    (h : ∀ i, ((∑ j ∈ range (c (a i)).1, (d (key c (a i) j)+1):ℕ):ℝ) ≤ T i) :
    Paid F a (table c d z e v ∘ a) T :=
  priced_inner (d:=fun r => d (key c r.1 r.2)) fc.fst
    (show Fixed F (initial z) by unfold initial Stack.zero; circuit)
    (install_paid fc fd fe fv) t h

end NR15.Flag.Numerical.Flatten

