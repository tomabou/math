import NR15.Port.Issue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Front
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag NR15.Flag.Renew Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {n p h m d j k b N H : ℕ}
  {T : I → Stage F} {X : I → Digit.Frame F} {U : I → ℝ}

def toll (δ : ℝ) (d : ℕ) (t : Stage F) := 1000000000 * Mid.budget δ d 0 0 t

theorem cube (t : Stage F) (d : ℕ) (p : 0 < δ) :
    (span t : ℝ) * ((radius t : ℝ)*(radius t)*(radius t)) ≤ Mid.budget δ d 0 0 t := by
  unfold Mid.budget Mid.unit
  have a := Real.one_le_rpow (show (1:ℝ) ≤ (Digit.Late.major (radius t):ℝ) by
    exact_mod_cast Mid.major_pos t) p.le
  have b : 1 ≤ (Mid.logs t:ℝ)^d := one_le_pow₀ (by exact_mod_cast Mid.logs_pos t)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact (le_mul_of_one_le_left (by positivity : 0 ≤ (span t:ℝ)) a).trans
      (le_mul_of_one_le_right (by positivity) b)
  exact_mod_cast Mid.cap_basic t 0 0

theorem broad (t : Stage F) (d : ℕ) (p : 0 < δ) :
    1 ≤ toll δ d t ∧ (span t:ℝ) ≤ toll δ d t ∧
      2*(t.rows:ℝ)*(span t) ≤ toll δ d t := by
  have r := Mid.radius_pos t
  have a := Mid.span_pos t
  have u := Tier.Study.radius_bound t
  have q : (1:ℝ) ≤ (radius t:ℝ) := by exact_mod_cast r
  have b : (t.rows:ℝ) ≤ (radius t:ℝ)*(radius t) := by exact_mod_cast u.1
  have l : 2*(t.rows:ℝ)*(span t) ≤ toll δ d t := by
    unfold toll
    calc
      _ ≤ 2*((radius t:ℝ)*(radius t)*(radius t))*(span t) := by
        have v := b.trans (le_mul_of_one_le_right (by positivity) q)
        gcongr
      _ = 2*((span t:ℝ)*((radius t:ℝ)*(radius t)*(radius t))) := by ring
      _ ≤ _ := by gcongr;norm_num;exact cube t d p
  have e : (span t : ℝ) ≤ 2*(t.rows:ℝ)*(span t) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ 2*t.rows by have := t.bounds;omega))
  exact ⟨(show (1:ℝ) ≤ (span t:ℝ) by exact_mod_cast a).trans (e.trans l),e.trans l,l⟩

private theorem charge (h n l z a y d : ℕ) (p : 0 < δ) (hl : l ≤ z) (hz : 1 ≤ z)
    (ha : 40*(h*h) ≤ y) (hc : h*h*h ≤ a) (k : 2 ≤ d) :
    ((40*(h*h):ℕ):ℝ)^δ * ((1000000000*(h*h)*n*h*l^2:ℕ):ℝ) ≤
      1000000000 * ((y:ℝ)^δ*n*(z:ℝ)^d * a) := by
  have f : (l:ℝ)^2 ≤ (z:ℝ)^d :=
    (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hl) 2).trans
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hz) k)
  have b : ((40*(h*h):ℕ):ℝ)^δ ≤ (y:ℝ)^δ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ha) p.le
  calc
    _ = 1000000000 * (((40*(h*h):ℕ):ℝ)^δ * n * (l:ℝ)^2 * (↑(h*h*h:ℕ):ℝ)) := by
      push_cast
      ring
    _ ≤ _ := by gcongr

theorem recharge (t : Stage F) (k : 2 ≤ d) (p : 0 < δ) :
    Renew.bill δ (radius t) (span t) (radius t) ≤ toll δ d t :=
  charge _ _ _ _ _ _ _ p
    (logFactor_mono (Nat.le_add_right (200*span t) (Digit.Late.major (radius t))))
    (Mid.logs_pos t) (Nat.mul_le_mul_right (radius t*radius t) (show 40 ≤ 100 by norm_num))
    (Mid.cap_basic t 0 0) k

theorem within (z : Station.Trimmed t x (span t)) (k : 2 ≤ d) (p : 0 < δ) :
    Renew.time δ t x ≤ toll δ d t := by
  obtain ⟨a,_,b⟩ := Tier.Study.radius_bound t
  exact (z.toState.stay.rate a b z.small
    (Nat.le_mul_of_pos_left _ (Mid.radius_pos t)) p).trans (recharge t k p)


end NR15.Port
