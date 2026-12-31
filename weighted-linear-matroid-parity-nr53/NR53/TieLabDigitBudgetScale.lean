import NR53.TieLabDigitEnough
import NR53.TieLabDigitFactor

/-! The terminal output dimensions depend only on the trial dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (t : Phase.Trial F) (ed : Edition F δ)

theorem output_size :
    (result t ed).h ≤ 4*t.m + 3 := by
  obtain ⟨n,a,h⟩ := marked_terminal t ed
  have z := (Phys.Bands.Level.complete h.ready).bound
  rw [h.rows] at z
  exact (Nat.succ_le_succ z)

theorem output_dims :
    let y := result t ed
    y.h ≤ 24*t.x.rows+3 ∧ y.cap ≤ t.maxRow ∧ y.span ≤ t.maxSpan ∧
    (Tight.height (parts t ed))+1 ≤ t.maxRow ∧ (Tight.width (parts t ed))+1 ≤ t.maxSpan ∧
    t.x.rows + 2*t.x.pairs + 1 ≤ t.maxSpan := by
  intro y
  have h : y.h ≤ 4*t.m+3 := output_size t ed
  have b := t.initial_size.1
  have p := t.pos
  change y.h ≤ _ ∧ t.x.rows+y.h+y.h+y.h+1 ≤ 40960*t.m ∧
    2*(t.x.pairs+y.h)+y.h+1 ≤ 40960*(t.m+2*(t.x.pairs+extra t.a)) ∧
    t.x.rows+y.h+y.h+1 ≤ 40960*t.m ∧
    2*(t.x.pairs+y.h)+1 ≤ 40960*(t.m+2*(t.x.pairs+extra t.a)) ∧
    t.x.rows + 2*t.x.pairs + 1 ≤ 40960*(t.m+2*(t.x.pairs+extra t.a))
  unfold Trial.m at *
  omega

/-! The panel and the compact directory use the same depths. -/
theorem log_depth :
    Phys.Bands.Level.Print.search (parts t ed).2.2.2.1 ≤ 120 * (logFactor t.maxSpan:ℝ) := by
  have d := board_log t (ed.data t) (ed.good t)
  unfold Phys.Bands.Level.Print.search
  exact_mod_cast d

/-! Charge all translated and printed output entries to the directory estimate. -/
theorem printing :
    Tight.priceOut (parts t ed) ≤ 120 * Rounds.directoryTime t := by
  obtain ⟨_,_,_,a,b,_⟩ := output_dims t ed
  have r : (Tight.height (parts t ed):ℝ)+1 ≤ t.maxRow := by exact_mod_cast a
  have s : (Tight.width (parts t ed):ℝ)+1 ≤ t.maxSpan := by exact_mod_cast b
  have q := log_depth t ed
  have l := zero_le_one.trans (Phys.Bands.Level.Print.search_pos (parts t ed).2.2.2.1)
  refine (mul_le_mul r (mul_le_mul s q l (by positivity))
    (mul_nonneg (by positivity) l) (by positivity)).trans_eq ?_
  unfold Rounds.directoryTime Trial.unitArea
  ring

/-! Bound the cost of repacking and the linear and directory operations. -/
theorem compression :
    Bundle.fullRate (9/4+δ) (result t ed) ≤
      ((1100000:ℝ)^((9:ℝ)/4+δ)*1100001) * allowance δ 2 t.source := by
  obtain ⟨_,a,b,_⟩ := output_dims t ed
  have q := Phase.pack_bound ed.e.pos 1 1100000 t.source (result t ed)
    (a.trans t.original_size.1) (b.trans t.original_size.2)
  norm_num only [Nat.cast_ofNat] at q
  exact q

theorem auxiliary :
    Tight.linear t + readAt t ed + Tight.priceOut (parts t ed) ≤ 361*t.reserveAt δ := by
  have l : Tight.linear t ≤ t.unitArea := by
    have u := t.line_le (output_dims t ed).2.2.2.2.2
    unfold Tight.linear
    push_cast at u
    exact u
  have a : readAt t ed ≤ 240*Rounds.directoryTime t := board_compile t _ (ed.good t)
  have h := printing t ed
  linarith only [a,h,l,t.input_le ed.e.pos,Tight.directory_reserve ed.e.pos t]

/-! Use the common logarithmic exponent for the entire trial. -/
theorem allowance_larger {ε : ℝ} {i j : ℕ} (a : δ ≤ ε) (v : i ≤ j)
    (x : Active F) : Phase.allowance δ i x ≤ Phase.allowance ε j x := by
  have m : 1 ≤ (x.val.rows:ℝ) := by exact_mod_cast x.property.1
  have n : 1 ≤ (logFactor (Phase.size x):ℝ) := by exact_mod_cast logFactor_pos _
  unfold Phase.allowance
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le m (by linarith only [a])) (by positivity))
    (pow_le_pow_right₀ n v) (by positivity) (by positivity)

def combined (ed : Edition F δ) :=
  factor ed.e ed.z + 362*Phase.Trial.amplification δ 1100000 +
    ((1100000:ℝ)^((9:ℝ)/4+δ)*1100001)

def exponent (ed : Edition F δ) := power ed.e ed.z

end NR53.Branched.Rescan.Outer
