import NR15.Tier.ZhEmbed
import NR15.Tier.ZgPay
import NR15.Tier.ZdBatch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Branched NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {X S Y : Type} {ι : Type*}
  {T : ι → ℝ}


variable {a : ι → X} {x y : ι → Refill.File F} {vs ws : ι → Fast.Ranges}
    {marks : ι → Mem Bool} {δ : ι → ℤ} {r : ι → ℕ} {masks : ι → Masks}

theorem collect_paid (p : Paid F a x T) (v : Paid F a vs T)
    (q : Paid F a masks T) (d : Paid F a r T)
    (t : Budget T) (b : ∀ i, charge (x i) (vs i) ≤ T i) (h : ∀ i, r i ≤ (x i).width) :
    Paid F a (fun i => collect (x i) (vs i) (masks i) (r i)) T := by
  let Y := Refill.File F × Masks × ℕ
  have z : Paid F a (fun i => selectors (x i) (masks i) (r i)) T := by
    exact (p.pair (q.pair d)).seq (Fixed.payTab (show Fixed F
      (fun x : Y => x.1.count) by wireStep)
      (.bit false) (show Fixed F (fun j : Y × ℕ => choose j.1.1 j.1.2.1 j.1.2.2 j.2) by
        wireStep) _ t (fun i => (room (b i)).nums))
  refine ((p.pair v).pair (z.pair d)).seq (compact_paid _ t ?_)
  intro i
  apply le_trans _ (room (b i)).grid
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast h i) _) (by positivity)

end NR15.Ruler
