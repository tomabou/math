import NR15.Tier.EditPay
/-! Charge sparse coordinate edits to the local grid budget. -/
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


include w h b
theorem paid_edit :
    Paid F (fun i => (x i,(y i).1,pack (x i) (y i),colors (x i) (y i)))
      (fun i => edit (x i) (y i)) (fun i => yard (x i)) := by
  let T := fun i => yard (x i)
  let A : I → EditData F := fun i => (x i,(y i).1,pack (x i) (y i),colors (x i) (y i))
  have u := yard_budget x
  have a := Paid.input (F:=F) (a:=A) (T:=T)
  have z := Fixed.payTab (F:=F) Fixed.right.fst (Fixed.num 0) Fixed.right A u
    (fun i => by change ((y i).1:ℝ) ≤ _; rw [w]; exact yard_line _)
  have g := (a.fst.thenFixed fixed_rack u).pair (a.fst.seq (paid_changes x)).fst
  apply (g.pair ((a.fst.seq (paid_localMap x h)).pair
    ((a.snd.fst.pair z).pair a.snd.snd))).seq
  apply (Feed.paid (fun i => ((rack (x i),changed (x i)),localMap (x i),every (y i).1,pack (x i) (y i),colors (x i) (y i))) (fun i => rack_pos (x i))
    (fun i => (b i).trans (by change _ ≤ rack (x i);unfold rack;omega))
    (fun z : Grid F => z) (by circuit)).mono
  intro i
  change Panel.rate (changed (x i)) (rack (x i)) (y i).1 ≤ yard (x i)
  rw [w]
  unfold yard Panel.rate
  gcongr
  exact h i

end NR15.Tier.Deal
