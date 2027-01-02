import NR53.AdaptMode
import NR53.FixedLogic

/-! The refined estimate stays below the existing whole-call charge. On every admissible input it agrees with the measured branches. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff

section
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}

def net (k : ℕ) (x : Request F) := min (fee k x) (price k x)

theorem net_eq (k : ℕ) (g : 0 < x.1.r) (l : 0 < x.2.1) : net k x = price k x := by
  apply min_eq_right
  cases h : x.2.2.2
  · exact (of_short (k:=k) h).2.le
  rw [fee,amount,ite_eq_left h]
  exact price_le l g k h

omit [Field F] [DecidableEq F] in
theorem primary_fst (x : Request F) : (primary x).1 = x.1 := by unfold primary;split <;> rfl
omit [Field F] [DecidableEq F] in
theorem primary_scale (x : Request F) : (primary x).2.1 = x.2.1 := by unfold primary;split <;> rfl

theorem fixed_primary (F : Type) [Field F] [DecidableEq F] : Fixed F (primary (F:=F)) := by
  let z := Fixed.var (F:=F) (X:=Request F)
  exact z.snd.snd.snd.branch
    (z.fst.pair (z.snd.fst.pair (z.fst.fst.snd.snd.snd.pair (Fixed.bit false)))) z

theorem test_fixed (k : ℕ) : Fixed F (fun y : Request F × ℕ =>
    y.1.2.2.2 && decide (y.1.2.1^5 ≤ y.1.1.s) && decide (cut k y.1 ≤ y.2)) := by
  have z := Fixed.var (F:=F) (X:=Request F × ℕ)
  exact (z.fst.snd.snd.snd.both
    ((z.fst.snd.fst.seq (fixed_power 5)).leN z.fst.fst.fst.snd.snd.snd)).both
    ((z.fst.seq (fixed_cut k)).leN z.snd)

def work (k : ℕ) (δ : ℝ) (x : Request F) (N : ℕ) :=
  (net k x:ℝ) * rate δ x.2.1 N

omit [Field F] [DecidableEq F] in
theorem pos_scale (p : 0 < x.1.r) (a : x.1.r ≤ x.2.1^12) : 0 < x.2.1 :=
  Nat.pos_of_ne_zero fun e => by have := p.trans_le a; simp [e] at this

theorem paid_first_le (k : ℕ) (δ : ℝ) (p : 0 < x.1.r) (a : x.1.r ≤ x.2.1^12) (N : ℕ) :
    (fee k (primary x):ℝ)*rate δ (primary x).2.1 N ≤ work k δ x N := by
  have l := pos_scale p a
  rw [work,net_eq k p l,primary_scale]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (first_le l p k))
    (by unfold rate Route.multiplier; positivity)

theorem work_room (k : ℕ) (h : 0 < δ) (p : 0 < x.1.r) (a : x.1.r ≤ x.2.1^12)
    (b : spanSize x.1.baseInput ≤ N) : (x.1.r:ℝ)*spanSize x.1.baseInput ≤ work k δ x N := by
  have l := pos_scale p a
  refine le_trans ?_ (paid_first_le k δ p a N)
  rw [primary_scale]
  have g : 0 < (primary x).2.1 := by rwa [primary_scale]
  refine mul_le_mul (Nat.cast_le.mpr (a.trans ?_)) ((Nat.cast_le.mpr b).trans
    (Route.multiplier_ge (by positivity) h.le N)) (by positivity) (by positivity)
  exact (congrArg (·^12) (primary_scale x)).symm.le.trans (first_floor g k)

end

/-! Charge the distance scan against the raw pair masks. The test takes the answer from the first execution as an input. -/
section
open Ordinary Rack Loom
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
variable (k : ℕ) (h : 0 < δ) (a : I → Request F) (n : I → ℕ)
    (p : ∀ i, 0 < (a i).1.r) (l : ∀ i, (a i).1.r ≤ (a i).2.1^12)
    (b : ∀ i, spanSize (a i).1.baseInput ≤ n i)

section

include h p l b

theorem work_span (i : I) : (spanSize (a i).1.baseInput:ℝ) ≤ work k δ (a i) (n i) :=
  (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (p i))).trans
    (work_room k h (p i) (l i) (b i))

theorem work_budget : Budget (fun i => work k δ (a i) (n i)) := by
  intro i
  have q : (a i).1.r ≤ spanSize (a i).1.baseInput := Nat.le_add_right _ _
  exact (Nat.one_le_cast.mpr ((p i).trans_le q)).trans (work_span k h a n p l b i)

theorem paid_candidate :
    Paid F a (fun i => candidate k (a i)) (fun i => work k δ (a i) (n i)) := by
  have u := (fixed_primary F).paid a (work_budget k h a n p l b)
  refine u.seq ((paid_invoke k h _ n ?_ ?_ ?_).mono (fun i =>
    paid_first_le k δ (p i) (l i) (n i)))
  · intro i;rw [primary_fst];exact p i
  · intro i;rw [primary_fst,primary_scale];exact l i
  · intro i;rw [primary_fst];exact b i

theorem paid_redo :
    Paid F (fun i => (a i,candidate k (a i))) (fun i => redo k (a i))
      (fun i => work k δ (a i) (n i)) := by
  have g := work_budget k h a n p l b
  have z := Paid.input (F:=F) (a:=fun i => (a i,candidate k (a i)))
    (T:=fun i => work k δ (a i) (n i))
  have d := z.fst.fst.seq (enter (fun i => (a i).1) p
    (fun i => work_room k h (p i) (l i) (b i)))
  have j (i : I) : ((a i).1.baseInput.pairs:ℝ) ≤ work k δ (a i) (n i) :=
    (Nat.cast_le.mpr (show (a i).1.baseInput.pairs ≤ spanSize (a i).1.baseInput by
      unfold spanSize;omega)).trans (work_span k h a n p l b i)
  have y := d.fst.fst.fst.snd.pair (d.fst.snd.fst.pair z.snd.fst)
  have v := y.seq (Route.paid_delta (fun i => (a i).1.baseInput)
    (fun i => (a i).1.start) (fun i => candidate k (a i)) g j)
  exact (z.fst.pair v).thenFixed (test_fixed k) g

end

/-! An exhaustive request combines the actual first result, its distance test, and exactly the necessary fallback branch into one charged program. -/
section

include h p l b

theorem paid_resolve :
    Paid F a (fun i => resolve k (a i)) (fun i => work k δ (a i) (n i)) := by
  have g := work_budget k h a n p l b
  refine (Paid.input.pair (paid_candidate k h a n p l b)).seq
    (Paid.choose g (paid_redo k h a n p l b) ?_ Paid.input.snd)
  let X := {i : I // redo k (a i) = true}
  have f := paid_reduced h (fun i : X => a i) (fun i => n i)
    (fun i => p i) (fun i => l i) (fun i => b i)
  refine Paid.input.fst.seq (f.mono ?_)
  intro i
  have s := pos_scale (p i) (l i)
  rw [work,net_eq k (p i) s,price,fallback,ite_eq_left i.property]
  apply mul_le_mul_of_nonneg_right _ (by unfold rate Route.multiplier;positivity)
  have g := (reduced_le (a i.val)).trans (observed_le (p i) (l i))
  have w := second_cap (p i) s
  exact Nat.cast_le.mpr (by omega)

end

end

end NR53.Interval
