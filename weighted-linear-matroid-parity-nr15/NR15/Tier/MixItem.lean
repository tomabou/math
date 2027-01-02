import NR15.Tier.MixCost
/-! The scan and active test run before the optional rectangular
product. A false test leaves an empty table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Passage
variable {I : Type*} (a : I → Passage F)
  {N : I → ℕ} {θ : I → ℝ} {δ : ℝ}

variable (k : I → ℕ)
abbrev arg (i : I) := (a i,k i)
abbrev whereAt (i : I) := list (a i) (k i)
abbrev step (i : I) := ticket (a i) (k i)
abbrev ok (i : I) := doIt (a i) (k i)
abbrev one (θ : I → ℝ) (δ : ℝ) (i : I) := work (a i) (θ i) δ (k i)
abbrev Active := {i // ok a k i = true}

theorem scan_list :
    Paid F (arg a k) (whereAt a k) (one a k θ δ) :=
  Fixed.payScan (show Fixed F (fun u : Passage F × ℕ =>
      2*pairs (x u.1 u.2)) by circuit)
    (show Fixed F (fun _ : Passage F × ℕ => Stream.blank) by circuit)
    (show Fixed F (fun v : ((Passage F × ℕ) × ℕ) × Stream.Index =>
      if flag v.1.1.1 v.1.1.2 v.1.2 then Stream.append v.2 v.1.2 else v.2) by circuit)
    _ (fun i => work_one _ _ _ _) (fun i => lines_le _ _ _ _)

theorem pay_check :
    Paid F (arg a k) (ok a k) (one a k θ δ) :=
  (Paid.input.pair (scan_list a k)).thenFixed
    (show Fixed F (fun v : (Passage F × ℕ) × Stream.Index =>
      decide (0 < v.2.1) && decide (rows (x v.1.1 v.1.2) ≤ (scene v.1.1).1.2)) by circuit)
    (fun i => work_one _ _ _ _)

theorem pay_ticket :
    Paid F (arg a k) (step a k) (one a k θ δ) :=
  (Paid.input.pair (scan_list a k)).thenFixed
    (show Fixed F (fun v : (Passage F × ℕ) × Stream.Index =>
      let y := v.1.1
      let j := v.1.2
      ((R y,D y),(x y j,s y j),(v.2.1,v.2.2.1),G y)) by circuit)
    (fun i => work_one _ _ _ _)

variable (p : 0 < δ) (v : ∀ i, Valid (a i) (N i) (θ i)) (h : ∀ i, k i < n (a i))
include p v h

theorem pay_compute :
    Paid F (arg a k) (fun i => compute (a i) (k i)) (one a k θ δ) := by
  let b := fun j : Active a k => step a k j
  have t (j : Active a k) := (v j.val).ready _ (h j.val) j.property
  have l := Thin.pay b p (t:=fun j => θ j.val) (fun j => (t j).1) (fun j => (t j).2)
  have q : Budget (one a k θ δ) := fun i => work_one _ _ _ _
  refine Paid.choose (b:=fun i => Thin.run (step a k i)) (d:=fun _ _ _ => 0)
    q (pay_check a k) ?_ ?_
  · exact ((pay_ticket a k).pull Subtype.val).seq
      (l.mono (fun j => charge_le _ _ _ _ j.property))
  exact ((Fixed.lit 0).empty.empty.paid (arg a k) q).pull Subtype.val

theorem pay_item :
    Paid F (arg a k) (fun i => item (a i) (k i)) (one a k θ δ) :=
  (scan_list a k).snd.snd.pair (pay_compute a k p v h)

end Passage
end NR15.Tier.Market
