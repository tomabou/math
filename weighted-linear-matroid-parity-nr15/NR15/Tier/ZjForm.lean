import NR15.Tier.ZhPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Branched NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {X S Y : Type} {ι : Type*}
  {T : ι → ℝ}


abbrev Record (F : Type) := (Masks × Masks) × Log.Book F × Log.Book F

def render (x y : Refill.File F) (vs ws : Fast.Ranges)
    (marks : Mem Bool) (δ : ℤ) (r : ℕ) : Record F :=
  let c := classifyBoth x y vs ws marks δ
  (c,collect x vs c.1 r,collect y ws c.2 r)

variable {a : ι → X} {x y : ι → Refill.File F} {vs ws : ι → Fast.Ranges}
    {marks : ι → Mem Bool} {δ : ι → ℤ} {r : ι → ℕ}

theorem render_paid (p : Paid F a x T) (q : Paid F a y T)
    (v : Paid F a vs T) (w : Paid F a ws T)
    (c : Paid F a marks T) (s : Paid F a δ T) (d : Paid F a r T)
    (t : Budget T) (b : ∀ i, charge (x i) (vs i) ≤ T i) (e : ∀ i, charge (y i) (ws i) ≤ T i)
    (h : ∀ i, r i ≤ (x i).width) (j : ∀ i, r i ≤ (y i).width) :
    Paid F a (fun i => render (x i) (y i) (vs i) (ws i) (marks i) (δ i) (r i)) T := by
  have f := both_paid p q v w c s t b e
  exact f.pair ((collect_paid p v f.fst d t b h).pair (collect_paid q w f.snd d t e j))

end NR15.Ruler
