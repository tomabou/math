import NR15.Flag.RotorPlan

/-! The local circuit budget is linear in the probe count in
either direction. The remaining bill uses the segment valuation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

variable {x y : Reel F} {z : Params} {G : Grid F}

open Dyad
variable {J : Job F}


theorem charges (f : ℕ → ℝ) (e : Bool) (n : ℕ) :
    ∑ t ∈ range n, f (visit n e t) = ∑ t ∈ range n, f t := by
  apply sum_bij (fun t _ => visit n e t)
  · exact fun _ m => mem_range.mpr (visit_lt (mem_range.mp m))
  · exact fun _ i _ j => visit_inj (mem_range.mp i) (mem_range.mp j)
  · exact fun t i => ⟨_,mem_range.mpr (visit_lt (e:=e) (mem_range.mp i)),
      visit_visit (mem_range.mp i)⟩
  exact fun _ _ => rfl

theorem small (s : Sound J.1 r) :
    ∑ t ∈ range (Journal.depth (plan J).2.1), Journal.small (plan J) t ≤
      (J.2.1.1.1:ℝ)*r+J.1.1 := by
  let f := fun t => Query.charge (J.1.2 t).2.2
  have c := charges f J.2.2.1 J.1.1
  have d := mul_le_mul_of_nonneg_left (c.trans_le s.cost)
    (Nat.cast_nonneg (α:=ℝ) J.2.1.1.1)
  have u : (J.1.1:ℝ) = ∑ _t ∈ range J.1.1, (1:ℝ) := by simp
  apply le_trans _ (add_le_add d u.ge)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t m
  change (J.2.1.1.1:ℝ)*Query.charge (queries J.1 (visit J.1.1 J.2.2.1 t)) + 1 ≤ _
  rw [asked (visit_lt (mem_range.mp m))]

def charge (δ : ℝ) (x : Reel F) (z : Params) (r C v : ℕ) :=
  (z.1.1:ℝ)*r+x.1+Debt.words δ (book x z) r C v

theorem minimum : 1 + (x.1:ℝ) ≤ charge δ x z r u v := by
  have l : 0 ≤ Journal.labour (book x z) r := by
    unfold Journal.labour Merge.price
    positivity
  have w : 0 ≤ Journal.factor δ (book x z) r := by unfold Journal.factor; positivity
  unfold charge Debt.words
  have y : 0 ≤ (Journal.limit (book x z):ℝ) *
      ((Journal.depth (book x z):ℝ) +
      (Journal.labour (book x z) r * Journal.depth (book x z) +
      Journal.factor δ (book x z) r * (10*(Journal.probes (book x z)).1*r + 18*u*v:ℝ))) := by
    positivity
  linarith [show 0 ≤ (z.1.1:ℝ)*r by positivity]

end NR15.Flag.Rotor

