import NR15.Tier.ScenePay
/-! Cost of applying the reduced basis change to the sparse family
and merging all affected slots into the common-coordinate list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR15.Tier.Stream SignedTerminal Trim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  (x : I → Hand F) (y : I → Output)
  (w : ∀ i, (y i).1 = 2*pairs (x i))
  (h : ∀ i, changed (x i) ≤ rack (x i))
  (b : ∀ i, (colors (x i) (y i)).1.1 ≤ 13*(rows (x i)+1))

abbrev ShiftData (F : Type) := Hand F × Index
abbrev MergeData (F : Type) := ShiftData F × ℕ × Builder.Palette
abbrev EditData (F : Type) := Hand F × ℕ × Grid F × Builder.Palette

include h in
theorem paid_localMap :
    Paid F x (fun i => localMap (x i)) (fun i => yard (x i)) := by
  apply (Paid.input.pair (paid_changes x)).seq
  exact Fixed.payRect Fixed.right.fst
    (show Fixed F (fun a : ShiftData F => 2*pairs a.1+1) by circuit)
    (show Fixed F (fun a : (ShiftData F × ℕ) × ℕ =>
      Q a.1.1.1 (target a.1.1.1 (a.1.1.2.2.1 a.1.2)-1) (axisAt a.1.1.1 (a.2-1))) by circuit)
    _ (yard_budget x) (fun i => room _ (h i) (Nat.add_le_add_left (rack_pos _) _))

include w h b

theorem paid_update :
    Paid F (fun i => (x i,(y i).1,colors (x i) (y i)))
      (fun i => palette (save (x i) (y i))) (fun i => yard (x i)) := by
  let T := fun i => yard (x i)
  have u := yard_budget x
  have v (i) : ((y i).1:ℝ) ≤ T i := by rw [w]; exact yard_line _
  have m (i) : (↑((colors (x i) (y i)).1.1+changed (x i):ℕ):ℝ) ≤ T i := by
    have q := h i
    have k : (colors (x i) (y i)).1.1 ≤ rack (x i) := (b i).trans (by unfold rack;omega)
    have e : (↑(rack (x i)+rack (x i):ℕ):ℝ) ≤ T i :=
      (Wire.GridOp.grid (m:=rack (x i)+rack (x i)) (t:=2*pairs (x i)+rack (x i))
        (T:=T i) (by have := rack_pos (x i);omega) (by have := rack_pos (x i);omega)
        (by rw [Nat.cast_add,Nat.cast_add];exact Panel.area (rack_pos _)) le_rfl le_rfl).1
    exact (Nat.cast_le.mpr (Nat.add_le_add k q)).trans e
  let a := Paid.input (F:=F) (a:=fun i => (x i,(y i).1,colors (x i) (y i))) (T:=T)
  apply ((a.fst.pair (a.fst.seq (paid_changes x))).pair a.snd).seq
  have l : Fixed F (fun z : MergeData F => z.2.2.1.1 + z.1.2.1) := by circuit
  exact ((l.paid _ u).pair (Fixed.payTab l (Fixed.num 0)
    (show Fixed F (fun z : MergeData F × ℕ =>
      if z.2 < z.1.2.2.1.1 then z.1.2.2.1.2 z.2 else z.1.1.2.2.1 (z.2-z.1.2.2.1.1)+1)
      by circuit) _ u m)).pair
    ((Fixed.payTab Fixed.right.fst (Fixed.num 0)
      (show Fixed F (fun z : MergeData F × ℕ =>
        clip (marked z.1.1.1) (z.1.2.2.2.1 z.2)) by circuit) _ u v).pair
      (Fixed.payTab Fixed.right.fst (Fixed.num 0)
        (show Fixed F (fun z : MergeData F × ℕ =>
          clip (marked z.1.1.1) (z.1.2.2.2.2 z.2)) by circuit) _ u v))

end NR15.Tier.Deal
