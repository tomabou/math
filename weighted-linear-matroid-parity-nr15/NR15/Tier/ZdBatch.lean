import NR15.Tier.ZdPay
import NR15.Tier.ZdClass
import NR53.StackRunFunding
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Branched NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {X S Y : Type} {ι : Type*}
  {T : ι → ℝ}


def charge (x : Refill.File F) (vs : Fast.Ranges) :=
  ((x.width:ℝ) + x.count + 1) * (vs.1.1 + 1:ℝ)

structure Room (x : Refill.File F) (vs : Fast.Ranges) (t : ℝ) : Prop where
  nums : (x.count:ℝ) ≤ t
  grid : (vs.1.1:ℝ) * (x.width+1:ℝ) ≤ t
  levels : (x.width:ℝ) * (vs.1.1+1:ℝ) ≤ t
  tags : (x.count:ℝ) * (vs.1.1+1:ℝ) ≤ t

theorem room {x : Refill.File F} {vs : Fast.Ranges} {t : ℝ}
    (b : charge x vs ≤ t) : Room x vs t := by
  unfold charge at b
  constructor <;> apply le_trans _ b <;>
    nlinarith [Nat.cast_nonneg (α:=ℝ) x.count,Nat.cast_nonneg (α:=ℝ) x.width,
      Nat.cast_nonneg (α:=ℝ) vs.1.1]

variable {a : ι → X} {x y : ι → Refill.File F} {vs ws : ι → Fast.Ranges}
    {marks : ι → Mem Bool} {δ : ι → ℤ} {c : ι → Mem ℕ}

theorem entries_paid (p : Paid F a x T) (v : Paid F a vs T) (r : Paid F a marks T)
    (t : Budget T) (b : ∀ i, charge (x i) (vs i) ≤ T i) :
    Paid F a (fun i => entries (x i).width (vs i) (marks i)) T := by
  have h := p.thenFixed (show Fixed F (fun x : Refill.File F => x.width) by wireStep) t
  exact (h.pair (v.pair r)).seq (pay_entries _ t (fun i => (room (b i)).grid))

theorem caps_paid (p : Paid F a x T) (v : Paid F a vs T) (r : Paid F a marks T)
    (t : Budget T) (b : ∀ i, charge (x i) (vs i) ≤ T i) :
    Paid F a (fun i => caps (x i) (vs i) (marks i)) T := by
  have h := p.thenFixed (show Fixed F (fun x : Refill.File F => x.width) by wireStep) t
  have d := p.seq (Fast.pay_totals x t (fun i => (room (b i)).nums))
  have u := entries_paid p v r t b
  exact (h.pair (v.pair (d.pair u))).seq (pay_heights _ t (fun i => (room (b i)).levels))

theorem classify_paid (p : Paid F a x T) (v : Paid F a vs T) (r : Paid F a marks T)
    (s : Paid F a δ T) (j : Paid F a c T)
    (t : Budget T) (b : ∀ i, charge (x i) (vs i) ≤ T i) :
    Paid F a (fun i => classify (x i) (vs i) (δ i) (c i) (marks i)) T := by
  have d := p.seq (Fast.pay_totals x t (fun i => (room (b i)).nums))
  have u := entries_paid p v r t b
  exact (((p.pair v).pair (s.pair j)).pair (d.pair u)).seq
    (paid_masks _ t (fun i => (room (b i)).tags))

theorem both_paid (p : Paid F a x T) (q : Paid F a y T)
    (v : Paid F a vs T) (w : Paid F a ws T) (r : Paid F a marks T)
    (s : Paid F a δ T) (t : Budget T)
    (b : ∀ i, charge (x i) (vs i) ≤ T i) (e : ∀ i, charge (y i) (ws i) ≤ T i) :
    Paid F a (fun i => classifyBoth (x i) (y i) (vs i) (ws i) (marks i) (δ i)) T := by
  have j := caps_paid p v r t b
  exact (classify_paid p v r s j t b).pair (classify_paid q w r s j t e)

end NR15.Ruler
