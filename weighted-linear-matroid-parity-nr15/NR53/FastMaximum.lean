import NR53.WallProcessorReady
import NR53.RouteInput
import NR53.Charge
import NR53.OrdinaryComplete

/-! The ordinary and truncated cardinality routines with their batched bounds. Both chart and raw-input entry points are compiled. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] [DecidableEq F] {a : State F}
    {d b k : ℕ} {s : ℝ} {I : Type*}

section
open NR53.Ladder.Wall

def deep (F : Type) [Field F] [DecidableEq F] : Higher F :=
  ((Classical.choice (compiled F)).processor.cache
    (Classical.choice (HI.simulated F))).collect.generator.builder.higher

def fast (F : Type) [Field F] [DecidableEq F] : Service F :=
  menu (HI.first F) (deep F).install

theorem fast_charge (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (hδ : 0 < δ) :
    Charged (2+δ) (oneRate (2+δ)) (fast F) :=
  ((Classical.choice (compiled F)).compiled_menu
    (Classical.choice (HI.simulated F)) δ hδ).charged

end

/-! Reusable calls from a supplied completion, with no dimension restriction except positive row count. One program is used for every cutoff. -/
def stop (x : Input F) (b : Answer) (L : ℕ) := output (fast F) x b L
def peak (a : State F) := stop a.1 a.2 a.1.rows
def completeTime (δ : ℝ) (x : Input F) :=
  Charged.fixedCost (2+δ) x + 490*(x.rows:ℝ)^((2:ℝ)/3)*logFactor x.rows*oneRate (2+δ) x

theorem stopped {x : Input F} {b : Answer} (v : Valid (x,b)) (p : 0 < x.rows) (L : ℕ) :
    Exit x b L (stop x b L) := finishes v p _ _

theorem peaked (v : Valid a) (p : 0 < a.1.rows) :
    Valid (a.1,peak a) ∧ singles (a.1,peak a) ⊆ singles a ∧ Best (a.1,peak a) := by
  have h := stopped (x := a.1) (b := a.2) v p a.1.rows
  exact ⟨h.valid,h.units,h.best⟩

theorem complete_min {δ : ℝ} (h : 0 < δ) {x : Input F} (p : 0 < x.rows) :
    1 ≤ completeTime δ x := by
  have g : 1 ≤ Charged.fixedCost (2+δ) x := by
    apply le_trans _ (wide_cover p (by linarith))
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos p
      (p.trans_le (Nat.le_add_right _ _)))
  apply g.trans
  apply le_add_of_nonneg_right
  apply mul_nonneg (by positivity)
  exact zero_le_one.trans ((fast_charge F h).one p)

theorem paid_peak {δ : ℝ} (h : 0 < δ) (x : I → State F)
    (v : ∀ i, Valid (x i)) (p : ∀ i, 0 < (x i).1.rows) :
    Paid F x (fun i => peak (x i)) (fun i => completeTime δ (x i).1) := by
  have z := fast_charge F h
  refine ((Fixed.var.pair Fixed.var.fst.fst.fst).paid x
    (T := fun i => completeTime δ (x i).1) (fun i => complete_min h (p i))).seq ?_
  exact (z.paid_output (fun i => (x i).1) (fun i => (x i).2)
    (fun i => (x i).1.rows) v p).mono fun i =>
    add_le_add le_rfl (z.paid_all rfl (v i) (p i))

/-! The logarithmic factors of O and O0 with row count r and width r plus the number of original columns. -/
section

def timeAt (g : ℝ) (x : Input F) :=
  (x.rows:ℝ)^g * spanSize x * (logFactor (spanSize x):ℝ)^2

variable {x : Input F} {δ α : ℝ}
omit [Field F] [DecidableEq F] in
theorem prep_cover (p : 0 < x.rows) :
    HI.runTime x ≤ 24*(x.rows:ℝ)*spanSize x*logFactor (spanSize x) := by
  have e : HI.span x.pairs x.rows (HI.room x) ≤ 5*spanSize x := by
    unfold HI.span spanSize HI.room;omega
  have m := logFactor_scale e
  have u : x.rows ≤ spanSize x := Nat.le_add_right _ _
  unfold HI.runTime HI.prepTime HI.levels HI.depth
  exact_mod_cast (calc
    _ ≤ (2*x.rows)*(2*spanSize x)*(6*logFactor (spanSize x)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) m
    _ = _ := by ring)

omit [Field F] [DecidableEq F] in
theorem price_cover (h : 0 ≤ δ) (p : 0 < x.rows) :
    oneRate (2+δ) x ≤
      25*(x.rows:ℝ)^((2+δ)-1)*spanSize x*logFactor (spanSize x) := by
  have q : (1:ℝ) ≤ x.rows := by exact_mod_cast p
  have l : (1:ℝ) ≤ logFactor (spanSize x) := by exact_mod_cast logFactor_pos _
  have u : (x.rows:ℝ) ≤ (x.rows:ℝ)^((2+δ)-1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le q (by linarith : (1:ℝ) ≤ (2+δ)-1)
  rw [oneRate,Greedy.rate,wideTime]
  have v := (prep_cover p).trans
    (show _ ≤ 24*(x.rows:ℝ)^((2+δ)-1)*spanSize x*logFactor (spanSize x) by gcongr)
  have g := le_mul_of_one_le_right
    (show 0 ≤ (x.rows:ℝ)^((2+δ)-1)*spanSize x by positivity) l
  linarith

omit [Field F] [DecidableEq F] in
theorem full_cover (h : 0 ≤ δ) (p : 0 < x.rows) (g : (1:ℝ)/4 ≤ α) (k : ℝ) (hk : 0 ≤ k) :
    Charged.fixedCost (2+δ) x +
      k*(x.rows:ℝ)^α*logFactor x.rows*oneRate (2+δ) x ≤
    (1+25*k)*timeAt (1+α+δ) x := by
  have t : (1:ℝ) ≤ x.rows := by exact_mod_cast p
  have l : (1:ℝ) ≤ logFactor (spanSize x) := by exact_mod_cast logFactor_pos _
  have a : (logFactor x.rows:ℝ) ≤ logFactor (spanSize x) :=
    Nat.cast_le.mpr (logFactor_mono (Nat.le_add_right _ _))
  have u : Charged.fixedCost (2+δ) x ≤ timeAt (1+α+δ) x := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le t (by linarith))
      (Nat.cast_nonneg _)
  have e : (x.rows:ℝ)^(1+α+δ) = (x.rows:ℝ)^α * (x.rows:ℝ)^(2+δ-1) := by
    rw [← Real.rpow_add (by positivity)];congr 1;ring
  rw [add_mul,one_mul]
  apply add_le_add u
  calc
    _ ≤ k*(x.rows:ℝ)^α * logFactor (spanSize x) *
        (25*(x.rows:ℝ)^((2+δ)-1)*spanSize x*logFactor (spanSize x)) :=
      mul_le_mul (by gcongr) (price_cover h p)
        (by unfold oneRate Greedy.rate wideTime HI.runTime;positivity) (by positivity)
    _ = _ := by rw [timeAt,e];ring

omit [Field F] [DecidableEq F] in
theorem full (h : 0 < δ) (p : 0 < x.rows) :
    completeTime δ x ≤ 12251*timeAt (5/3+δ) x := by
  have g := full_cover h.le p (by norm_num : (1:ℝ)/4 ≤ 2/3) 490 (by norm_num)
  norm_num at g
  exact g

end

/-! A maximum-cardinality call with raw input. The optimized service includes the initial change of coordinates in its bound. -/
section
variable {x : Input F} {δ : ℝ}

omit [Field F] [DecidableEq F] in
theorem product_cover (g : ℝ) (u : 1 ≤ g) (p : 0 < x.rows) :
    (x.rows:ℝ)*spanSize x ≤ timeAt g x := by
  have r : (1:ℝ) ≤ x.rows := by exact_mod_cast p
  have l : (1:ℝ) ≤ logFactor (spanSize x) := by exact_mod_cast logFactor_pos _
  have h := Real.rpow_le_rpow_of_exponent_le r u
  rw [Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))

omit [Field F] [DecidableEq F] in
theorem raw_cover (h : 0 < δ) (p : 0 < x.rows) :
    ((x.rows:ℝ)+1)*((↑(2*x.pairs):ℝ)+1) ≤ 2*timeAt (5/3+δ) x := by
  have r : (1:ℝ) ≤ x.rows := by exact_mod_cast p
  have a : (↑(2*x.pairs):ℝ)+1 ≤ spanSize x := by unfold spanSize;push_cast;linarith
  calc
    _ ≤ (2*x.rows:ℝ)*spanSize x := mul_le_mul (by linarith) a (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc];gcongr;apply product_cover _ (by linarith) p

omit [Field F] [DecidableEq F] in
theorem time_low (h : 0 < δ) (p : 0 < x.rows) : 1 ≤ timeAt (5/3+δ) x := by
  apply le_trans _ (product_cover _ (by linarith) p)
  exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos p (p.trans_le (Nat.le_add_right _ _)))

theorem paid_peak_fast (h : 0 < δ) (x : I → State F)
    (v : ∀ i, Valid (x i)) (p : ∀ i, 0 < (x i).1.rows) :
    Paid F x (fun i => peak (x i)) (fun i => timeAt (5/3+δ) (x i).1) :=
  (paid_peak h x v p).grow 12251 fun i => by rw [Nat.cast_ofNat];exact full h (p i)

def maximum (x : Input F) := peak (allUnits x)

theorem maximum_spec (p : 0 < x.rows) :
    Valid (x,maximum x) ∧ Best (x,maximum x) := by
  have y := peaked (units_valid x) p
  exact ⟨y.1,y.2.2⟩

theorem paid_maximum (h : 0 < δ) (x : I → Input F) (b : ∀ i, 0 < (x i).rows) :
    Paid F x (fun i => maximum (x i)) (fun i => timeAt (5/3+δ) (x i)) := by
  have v := paid_peak_fast h (fun i => allUnits (x i)) (fun _ => units_valid _) b
  exact ((Fixed.var.pair ((Fixed.bit false).empty.pair (Fixed.bit true).empty)).paid x
    (T := fun i => timeAt (5/3+δ) (x i)) (fun i => time_low h (b i))).seq v

end

end NR53.Ordinary.Route
