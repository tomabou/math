import NR53.AlarmMargin
import NR53.AlarmShape

/-! The two scans charge absolute values, comparisons and reads one price at a time. No full-vector comparison is involved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}
variable {a₁ : X → Twin (Mem ℤ)} {v₁ : X → Mem ℤ} {u : X → Plan} {Q₁ : X → Clocks}

theorem radius_paid (p : Fixed F v₁) (r : Fixed F m₁)
    (b : Budget T) (e : ∀ i, (m₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => radius (v₁ (x i)) (m₁ (x i))) T := by
  have t := Fixed.var (X:=(X × ℕ) × ℤ) (F:=F)
  exact r.payScan (Fixed.int 0)
    (fixed_max t.snd (fixed_abs ((t.fst.fst.seq p).get t.fst.snd))) x b e

theorem bound_paid (p : Fixed F a₁) (r : Fixed F m₁) (s : Fixed F i₁) (t : Fixed F t₁)
    (b : Budget T) (e : ∀ i, (m₁ (x i):ℝ) ≤ T i) (l : ∀ i, (i₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => bound (m₁ (x i)) (i₁ (x i)) (t₁ (x i)) (a₁ (x i))) T := by
  have v := (radius_paid p.fst r b e).pair (radius_paid p.snd s b l)
  have f := Fixed.var (X:=(ℤ × ℤ) × ℕ) (F:=F)
  exact (v.pair (t.paid x b)).thenFixed
    (((f.fst.fst.plus f.fst.snd).plus (f.snd.asInt.plus f.snd.asInt)).plus (Fixed.int 1)) b

/-! Compute the dyadic sizes by scalar logarithms followed by doubling loops. A plan can be constructed from the dimensions and the price ceiling, without being handed precomputed logarithms or powers. -/
theorem paid_power {d : I → ℕ} (v : Budget T) (l : ∀ i, (d i:ℝ) ≤ T i) :
    Paid F d (fun i => 2^d i : I → ℕ) T := by
  have p := Fixed.var (X:=(ℕ × ℕ) × ℕ) (F:=F)
  exact (Fixed.var.payScan (Fixed.num 1) ((Fixed.num 2).times p.snd) d v l).congr
    (fun _ => depth_power)

theorem spec_paid (r : Fixed F m₁) (s : Fixed F i₁) (b : Budget T)
    (l : ∀ i, (extra (i₁ (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => spec (m₁ (x i)) (i₁ (x i))) T := by
  have q (i) : (logFactor (i₁ (x i)):ℝ) ≤ T i := by
    specialize l i;unfold extra at l;push_cast at l;linarith
  have p := (s.asInt.paid x b).seq (paid_log F _ b q)
  have g := p.thenFixed (Fixed.var.inc (Fixed.num 1)) b
  exact (r.paid x b).pair (g.pair (g.seq (paid_power b l)))

theorem design_paid (r : Fixed F m₁) (s : Fixed F i₁) (b : Budget T)
    (h : Paid F x (fun i => e₁ (x i)) T)
    (l : ∀ i, (extra (i₁ (x i)):ℝ) ≤ T i)
    (q : ∀ i, (extra (m₁ (x i)):ℝ) ≤ T i) :
    Paid F x (fun i => design (m₁ (x i)) (i₁ (x i)) (e₁ (x i))) T :=
  h.pair ((spec_paid r s b l).pair (spec_paid s r b q))

end NR53.Alarm
