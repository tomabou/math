import NR53.GainRate

/-! For ordinary retry counts outside the square-root range use both bounds for the same fast run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p₀ h₀ u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p₀} {S T : Selection h₀}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}
open Ordinary.Route

section
variable (h : 0 < δ) (a : I → Request F) (n : I → ℕ)
    (p : ∀ i, 0 < (a i).1.r) (l : ∀ i, (a i).1.r ≤ (a i).2.1^12)
    (b : ∀ i, spanSize (a i).1.baseInput ≤ n i)

include h p l b

theorem paid_regular :
    Paid F a (fun i => (a i).1.rapid)
      (fun i => (rapidUnits (a i).2.1 (a i).1:ℝ)*rate δ (a i).2.1 (n i)) := by
  let t := fun i => (a i).1
  let u := fun i => (a i).2.1
  let H := fun i => rapidUnits (u i) (t i)
  apply Paid.input.fst.seq
  refine run_bent h t u n p l b (fast_charge F h) H
    (fun i hi => rapid_floor hi (t i)) 42000 ?_
  intro i
  rw [Nat.cast_ofNat]
  have v := (fast_charge F h).bent_le (x:=(t i).baseInput) (p i) (t i).start (t i).r
  apply both_bounds
  · exact v.trans (bill_high h (valid _ (t i).sized) (p i) (l i) (b i))
  exact bill_slot_fast (v:=u i) (N:=n i) h (valid (t i).tray (t i).sized) (p i) (l i) (b i) (t i).s

end

/-! Pay for the fifth root, the cutoff and a full execution of the original search up to the cutoff. -/
section

def trialCost (δ : ℝ) (x : Request F) (N : ℕ) :=
  (trialUnits x.2.1 x.1 : ℝ) * rate δ x.2.1 N

theorem trial_positive (p : 0 < x.1.r) (a : x.1.r ≤ x.2.1^12) : 0 < x.2.1 :=
  Nat.pos_of_ne_zero fun e => by have := p.trans_le a; simp [e] at this

theorem cost_lower (h : 0 < δ) (p : 0 < x.1.r) (a : x.1.r ≤ x.2.1^12)
    (b : spanSize x.1.baseInput ≤ N) (f : x.2.1^12 ≤ k) :
    ((x.1.r:ℝ)*spanSize x.1.baseInput ≤ (k:ℝ)*rate δ x.2.1 N) ∧
    ((x.2.1:ℝ) ≤ (k:ℝ)*rate δ x.2.1 N) := by
  have j := room (x:=x.1.baseInput) h.le p a b (g:=1) le_rfl
  rw [Real.rpow_one] at j
  have g : 0 < N := p.trans_le ((Nat.le_add_right _ _).trans b)
  have z : 1 ≤ rate δ x.2.1 N :=
    (show (1:ℝ) ≤ N by exact_mod_cast g).trans (multiplier_ge (p.trans_le a) h.le N)
  exact ⟨j.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr f) (zero_le_one.trans z)),
    (Nat.cast_le.mpr ((Nat.le_self_pow (by decide) _).trans f)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) z)⟩

theorem fixed_cap : Fixed F (fun z : ℕ × ℕ × ℕ => min z.1 (z.2.1*z.2.2)) := by
  have v := Fixed.var (F:=F) (X:=ℕ × ℕ × ℕ)
  have w := v.snd.fst.times v.snd.snd
  exact (Fixed.by_test (v.fst.atMost w) v.fst w).congr (by intro i;simp [min_def])

variable (h : 0 < δ) (a : I → Request F) (n : I → ℕ)
    (p : ∀ i, 0 < (a i).1.r) (l : ∀ i, (a i).1.r ≤ (a i).2.1^12)
    (b : ∀ i, spanSize (a i).1.baseInput ≤ n i)
include h p l b

theorem trial_bounds (i : I) :
    (1 ≤ trialCost δ (a i) (n i)) ∧
    ((a i).1.r:ℝ)*spanSize (a i).1.baseInput ≤ trialCost δ (a i) (n i) ∧
    ((a i).2.1:ℝ) ≤ trialCost δ (a i) (n i) := by
  have e := trial_positive (p i) (l i)
  have t := cost_lower h (p i) (l i) (b i) (trial_floor e (a i).1)
  exact ⟨(Nat.one_le_cast.mpr e).trans t.2,t⟩

theorem paid_lengthLimit :
    Paid F a (fun i => lengthLimit (a i).2.1 (a i).1)
      (fun i => trialCost δ (a i) (n i)) := by
  let T := fun i => trialCost δ (a i) (n i)
  have g := trial_bounds h a n p l b
  have w : Budget T := fun i => (g i).1
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  have s := z.snd.fst
  have r := z.fst.seq (enter (fun i => (a i).1) p (fun i => (g i).2.1))
  exact (r.fst.fst.fst.fst.pair (z.fst.fst.snd.snd.snd.pair s)).thenFixed fixed_cap w

theorem paid_firstTry :
    Paid F a (fun i => firstTry (a i).2.1 (a i).1)
      (fun i => trialCost δ (a i) (n i)) := by
  let t := fun i => (a i).1
  let s := fun i => (a i).2.1
  have g := trial_bounds h a n p l b
  have z := enter t p (T:=fun i => trialCost δ (a i) (n i)) (fun i => (g i).2.1)
  have v := (fast_charge F h).paid_loop (fun i => (t i).baseInput) (fun i => (t i).start)
    (fun i => lengthLimit (s i) (t i)) (fun i => valid (t i).tray (t i).sized) p
  apply ((Paid.input.fst.seq z).pair (paid_lengthLimit h a n p l b)).seq
  apply v.grow 42000
  intro i
  rw [Nat.cast_ofNat]
  refine (bill_high h (valid (t i).tray (t i).sized) (p i) (l i) (b i)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by unfold multiplier;positivity)
  exact Nat.cast_le.mpr (max_le_max le_rfl (Nat.mul_le_mul_right _ (le_max_left _ _)))

end

/-! The alternative complete run is paid only on a measured crossing. The first output is passed to the distance scan and kept on the other branch. -/
section
variable (h : 0 < δ) (a : I → Request F) (n : I → ℕ)
    (p : ∀ i, 0 < (a i).1.r) (l : ∀ i, (a i).1.r ≤ (a i).2.1^12)
    (b : ∀ i, spanSize (a i).1.baseInput ≤ n i)

section

include h p l b

theorem paid_crossing :
    Paid F (fun i => (a i,firstTry (a i).2.1 (a i).1))
      (fun i => decide (lengthLimit (a i).2.1 (a i).1 ≤ measured (a i).2.1 (a i).1))
      (fun i => trialCost δ (a i) (n i)) := by
  let T := fun i => trialCost δ (a i) (n i)
  have g := trial_bounds h a n p l b
  have w : Budget T := fun i => (g i).1
  have z := Paid.input (F:=F) (a:=fun i => (a i,firstTry (a i).2.1 (a i).1)) (T:=T)
  have d := z.fst.fst.seq (enter (fun i => (a i).1) p (fun i => (g i).2.1))
  have j (i : I) : ((a i).1.baseInput.pairs:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (show (a i).1.baseInput.pairs ≤ spanSize (a i).1.baseInput by
      unfold spanSize;omega)).trans
      ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (p i))).trans (g i).2.1)
  have y := d.fst.fst.fst.snd.pair (d.fst.snd.fst.pair z.snd.fst)
  have v := y.seq (Route.paid_delta (fun i => (a i).1.baseInput)
    (fun i => (a i).1.start) (fun i => firstTry (a i).2.1 (a i).1) w j)
  exact ((z.fst.seq (paid_lengthLimit h a n p l b)).pair v).thenFixed
    (Fixed.left.atMost Fixed.right) w

theorem paid_squareTry (e : ∀ i, band (a i).2.1 (a i).1.s)
    (g : ∀ i, lengthLimit (a i).2.1 (a i).1 ≤ measured (a i).2.1 (a i).1) :
    Paid F a (fun i => squareTry (a i).1) (fun i => trialCost δ (a i) (n i)) := by
  let t := fun i => (a i).1
  let T := fun i => trialCost δ (a i) (n i)
  have z : Paid F a (fun i => entry (t i).state) T :=
    Paid.input.fst.seq (enter t p (fun i => (trial_bounds h a n p l b i).2.1))
  have w := SquareRoot.paid_result h (Fifth.ready F h) (fun i => (t i).baseInput)
    (fun i => (t i).start) (fun i => (t i).r) (fun i => valid (t i).tray (t i).sized)
    p (fun _ => le_rfl)
  apply (z.pair z.fst.fst.fst.fst).seq
  apply w.grow 6250
  intro i
  have f := square_covered (p i) (e i) (g i)
  have c := charge_square (x:=(t i).baseInput) h (p i) (l i) (b i)
  rw [Nat.cast_ofNat]
  exact c.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr f) (by unfold rate multiplier;positivity)) (by norm_num))

theorem paid_retryAt (e : ∀ i, band (a i).2.1 (a i).1.s) :
    Paid F a (fun i => retryAt (a i).2.1 (a i).1)
      (fun i => trialCost δ (a i) (n i)) := by
  have w : Budget (fun i => trialCost δ (a i) (n i)) := fun i => (trial_bounds h a n p l b i).1
  apply (Paid.input.pair (paid_firstTry h a n p l b)).seq
  apply Paid.test (p:=fun i => lengthLimit (a i).2.1 (a i).1 ≤ measured (a i).2.1 (a i).1)
    w (paid_crossing h a n p l b)
  · let J := {i // lengthLimit (a i).2.1 (a i).1 ≤ measured (a i).2.1 (a i).1}
    have q := paid_squareTry h (fun i : J => a i) (fun i => n i) (fun i => p i)
      (fun i => l i) (fun i => b i) (fun i => e i) (fun i => i.property)
    apply Paid.input.fst.seq
    apply q.congr
    intro i;rw [retryAt,ite_eq_left i.property]
  · apply Paid.input.snd.congr
    intro i;rw [retryAt,ite_eq_right i.property]

end

/-! The high band test is computed from the request with no additional oracle. -/
section

include h p l b

theorem paid_hybrid :
    Paid F a (fun i => hybrid (a i).2.1 (a i).1)
      (fun i => (reducedHigh (a i).2.1 (a i).1:ℝ)*rate δ (a i).2.1 (n i)) := by
  let T := fun i => (reducedHigh (a i).2.1 (a i).1:ℝ)*rate δ (a i).2.1 (n i)
  have w (i) : 0 < (a i).2.1 := trial_positive (p i) (l i)
  have g (i) : ((a i).2.1:ℝ) ≤ T i :=
    (cost_lower h (p i) (l i) (b i) (high_floor (w i) (a i).1)).2
  have z : Budget T := fun i => (Nat.one_le_cast.mpr (w i)).trans (g i)
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have r := x.snd.fst
  have c := ((r.thenFixed (fixed_power 9) z).pair x.fst.fst.snd.snd.snd).thenFixed
    (Fixed.left.lt Fixed.right) z
  apply Paid.test (p:=fun i => band (a i).2.1 (a i).1.s) z c
  · let J := {i // band (a i).2.1 (a i).1.s}
    have k := paid_retryAt h (fun i : J => a i) (fun i => n i) (fun i => p i)
      (fun i => l i) (fun i => b i) (fun i => i.property)
    apply (k.congr (fun i => (show retryAt (a i).2.1 (a i).1 = hybrid (a i).2.1 (a i).1
      by rw [hybrid,ite_eq_left i.property]))).mono
    intro i;unfold T trialCost;rw [reducedHigh,ite_eq_left i.property]
  · let J := {i // ¬band (a i).2.1 (a i).1.s}
    have k := (paid_regular h a n p l b).pull (fun i : J => i.val)
    apply (k.congr (fun i => (show (a i).1.rapid = hybrid (a i).2.1 (a i).1
      by rw [hybrid,ite_eq_right i.property]))).mono
    intro i;unfold T;rw [reducedHigh,ite_eq_right i.property]

end

end

end NR53.Interval
