import NR53.PloverMass
import NR53.RecoveryArea

/-! Deposit for a physical node. A constant multiple of the local rectangle price covers the normalized callback solver, gates, and all ordinary terminal children. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I]
  {S Y : H → Finset I} {M : Finset I} {x y : H}

section
open Substitute
variable {δ : ℝ}

def unitPrice (δ : ℝ) (M : Finset I) (S Y : H → Finset I) (x : H) :=
  charge δ (heavy M Y x).card (light M S Y x).card (fringe S Y x).card (rowMass M S Y x) (width I)

def factor (δ : ℝ) := Batch.load (9/4+δ)*8000+8
def deposit (δ : ℝ) (M : Finset I) (S Y : H → Finset I) (x : H) :=
  factor δ * unitPrice δ M S Y x

theorem one_factor (h : 0 < δ) : 1 ≤ factor δ := by
  have p : 0 ≤ Batch.factor (9/4+δ) :=
    zero_le_two.trans (Batch.factor_low (by linarith))
  unfold factor Batch.load
  linarith [mul_nonneg p (show (0:ℝ) ≤ 2^(9/4+δ+1) by positivity)]

theorem one_unit (h : 0 < δ) (M : Finset I) (S Y : H → Finset I) (x : H) :
    1 ≤ unitPrice δ M S Y x :=
  (cover h (inside_box M S Y x)).2.2

theorem deposit_one (h : 0 < δ) (M : Finset I) (S Y : H → Finset I) (x : H) :
    1 ≤ deposit δ M S Y x :=
  one_le_mul_of_one_le_of_one_le (one_factor h) (one_unit h M S Y x)

theorem terminal_slots (h : 0 < δ) (M : Finset I) (S Y : H → Finset I) (x : H)
    {n : ℕ} (u : n ≤ 8*((light M S Y x).card+1)) :
    Batch.load (9/4+δ) * (8000*unitPrice δ M S Y x) + n ≤ deposit δ M S Y x := by
  have b : (n:ℝ) ≤ 8*(area M S Y x:ℝ) := by
    have l : (light M S Y x).card+1 ≤ area M S Y x :=
      (Nat.le_mul_of_pos_right _ (width_pos I)).trans (Nat.le_add_left _ _)
    exact_mod_cast u.trans (Nat.mul_le_mul_left 8 l)
  have e : (area M S Y x:ℝ) ≤ unitPrice δ M S Y x := (cover h (inside_box M S Y x)).2.1
  unfold deposit factor
  linarith only [b,e]

def global (δ : ℝ) (m N : ℕ) :=
  factor δ * rate δ m N * (16*((m:ℝ)*N)*logFactor m)

theorem total (h : 0 < δ) (t : Cuts S Y M) (n : Fintype.card H ≤ 12*mass M) :
    ∑ x, deposit δ M S Y x ≤ global δ (mass M) (width I) := by
  have v : (∑ x, (area M S Y x:ℝ)) ≤ 16*((mass M:ℝ)*width I)*logFactor (mass M) := by
    exact_mod_cast t.total n
  exact collect_rates h univ _ (zero_le_one.trans (one_factor h)) (mass_pos M)
    (fun x _ => rowMass_le M S Y x) v

theorem subtotal (h : 0 < δ) (t : Cuts S Y M) (z : H)
    (n : (below S z).card ≤ 12 * mass (rows M S z)) :
    fund S (deposit δ M S Y) z ≤ global δ (mass (rows M S z)) (width I) := by
  have v : (∑ x ∈ below S z, (area M S Y x:ℝ)) ≤
      16*((mass (rows M S z):ℝ)*width I)*logFactor (mass (rows M S z)) := by
    exact_mod_cast t.below_area z n
  refine collect_rates h (below S z) (factor δ) (zero_le_one.trans (one_factor h)) (mass_pos _) ?_ v
  intro x hx
  rw [t.rowMass_eq]
  exact Nat.succ_le_succ (card_le_card (inter_subset_inter_right (mem_below.mp hx)))

end

/-! Subtree height pays for both the physical descent and the padded binary substitution within each node. This allowance is computed by scalar index arithmetic. -/
section

omit [Fintype I] in
theorem nonempty (S : H → Finset I) (x : H) : 0 < (below S x).card :=
  card_pos.mpr ⟨x,mem_below.mpr Subset.rfl⟩

def height (M : Finset I) (S : H → Finset I) (x : H) :=
  (below S x).card * (8*mass M+3)

def gate (M : Finset I) (S : H → Finset I) (x : H) :=
  ((below S x).card-1) * (8*mass M+3)+1

def fuel (m : ℕ) := 12*m*(8*m+3)+1

variable {m n : ℕ}
omit [Fintype I] in
theorem gate_pos (M : Finset I) (S : H → Finset I) (x : H) : 0 < gate M S x :=
  Nat.succ_pos _

omit [Fintype I] in
theorem rank (M : Finset I) (S : H → Finset I) (x : H) (w : n ≤ 8*mass M) :
    gate M S x + 1 + Nat.clog 2 n < height M S x := by
  have l : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have p := nonempty S x
  unfold gate height
  rw [Nat.sub_mul,one_mul]
  have t := Nat.mul_le_mul_right (8*mass M+3) (show 1 ≤ (below S x).card from p)
  rw [one_mul] at t
  omega

omit [Fintype I] in
theorem sub_rank (M : Finset I) (l : S y ⊂ S x) : height M S y < gate M S x :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (deeper l)))

omit [Fintype I] in
theorem enough (M : Finset I) (S : H → Finset I) (x : H)
    (b : Fintype.card H ≤ 12*mass M) : height M S x < fuel (mass M) :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right _ ((card_le_univ _).trans b))

theorem fixed_fuel {F X : Type} [Field F] [DecidableEq F] {n : X → ℕ}
    (g : Fixed F n) : Fixed F (fun x => fuel (n x)) :=
  (((Fixed.num 12).times g).times (((Fixed.num 8).times g).inc (.num 3))).inc (.num 1)

end

/-! A single constant for all shapes, including highly rectangular ones. -/
section
open Substitute
variable {δ : ℝ}

def target (δ : ℝ) (m N : ℕ) :=
  WideChoice.tariff (9/4+δ) m N * logFactor m * logFactor N

def constantFor (δ : ℝ) := factor δ * (8:ℝ)^(9/4+δ+1) * 16 * 641

theorem target_nn (δ : ℝ) (m N : ℕ) : 0 ≤ target δ m N :=
  mul_nonneg (mul_nonneg (WideChoice.nonneg ..) (by positivity)) (by positivity)

theorem target_area (h : 0 < δ) {m N : ℕ} (p : 0 < m) :
    (m:ℝ)*N ≤ target δ m N :=
  (WideChoice.cover p (show 2 ≤ 9/4+δ by linarith)).trans
    (le_mul_of_one_le_right (WideChoice.nonneg ..) (Nat.one_le_cast.mpr (logFactor_pos m)) |>.trans
      (le_mul_of_one_le_right (mul_nonneg (WideChoice.nonneg ..) (by positivity))
        (Nat.one_le_cast.mpr (logFactor_pos N))))

theorem target_one (h : 0 < δ) {m N : ℕ} (p : 0 < m) (q : 0 < N) :
    1 ≤ target δ m N :=
  (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr p) (Nat.one_le_cast.mpr q)).trans
    (target_area h p)

theorem target_plain (δ : ℝ) (m N : ℕ) :
    target δ m N ≤ (m:ℝ)^(5/4+δ)*N*logFactor m*logFactor N := by
  unfold target
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by positivity)
  simpa only [wideTime,show 9/4+δ-1 = 5/4+δ by ring] using WideChoice.use_plain (9/4+δ) m N

theorem target_width (δ : ℝ) (m : ℕ) {n N : ℕ} (a : n ≤ N) :
    target δ m n ≤ target δ m N := by
  have q : WideChoice.tariff (9/4+δ) m n ≤ WideChoice.tariff (9/4+δ) m N :=
    min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (by positivity))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (WideChoice.span_mono le_rfl a))
        (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_right q (by positivity))
    (Nat.cast_le.mpr (logFactor_mono a)) (by positivity)
      (mul_nonneg (WideChoice.nonneg ..) (by positivity))

theorem target_mono (h : 0 < δ) {m n N w : ℕ} (p : m ≤ n) (q : N ≤ w) :
    target δ m N ≤ target δ n w := by
  have z := WideChoice.increase (show 2 ≤ 9/4+δ by linarith) p q
  exact mul_le_mul
    (mul_le_mul z (Nat.cast_le.mpr (logFactor_mono p)) (by positivity) (WideChoice.nonneg ..))
    (Nat.cast_le.mpr (logFactor_mono q)) (by positivity)
      (mul_nonneg (WideChoice.nonneg ..) (by positivity))

theorem global_bound (h : 0 < δ) {m N : ℕ} (_p : 0 < m) :
    global δ m N ≤ constantFor δ * target δ m N := by
  have e : (logFactor (640*N):ℝ) ≤ 641*logFactor N := by
    exact_mod_cast logFactor_scale (m:=640*N) (n:=N) (k:=640) le_rfl
  have r := WideChoice.share_total (show 2 ≤ 9/4+δ by linarith) m N
  have u := mul_le_mul r e (by positivity)
    (mul_nonneg (by positivity) (WideChoice.nonneg ..))
  have g := zero_le_one.trans (one_factor h)
  have y := mul_le_mul_of_nonneg_left u (show 0 ≤ factor δ * 16 * logFactor m by positivity)
  unfold global rate gain constantFor target
  linarith only [y]

theorem cap (h : 0 < δ) (t : Cuts S Y M) (n : Fintype.card H ≤ 12*mass M) (x : H) :
    fund S (deposit δ M S Y) x ≤ constantFor δ * target δ (mass M) (width I) :=
  (limit (S:=S) (fun y => zero_le_one.trans (deposit_one h M S Y y)) x).trans
    ((total h t n).trans (global_bound h (mass_pos _)))

end

end NR53.Recovery
