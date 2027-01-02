import NR53.ProductCode
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Solve the actual block recurrence by a strict geometric gap. The
fixed size of the coefficient tables is absorbed only in the constant. -/
set_option autoImplicit false
namespace NR53
theorem recurrence_bound {q R : ℕ} {s : ℝ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hr : (R:ℝ) < (q:ℝ)^s) (H K : ℕ) :
    ∃ C : ℕ, ∀ d : ℕ,
      (Recipe.time R H (fun a => K*(q^a)^2) d : ℝ) ≤ C*((q^d:ℕ):ℝ)^s := by
  let z := (q:ℝ)^s
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hz : 1 ≤ z := Real.one_le_rpow q1 (by linarith)
  have hqz : (q:ℝ)^2 ≤ z := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le q1 hs
  have gap : 0 < z - R := sub_pos.mpr hr
  obtain ⟨C,hC⟩ := exists_nat_gt (max (H:ℝ) ((H+R*((K:ℝ)+2))/(z-R)))
  have lo : (H:ℝ) ≤ C := (le_max_left _ _).trans hC.le
  have term : H+R*((K:ℝ)+2) ≤ C*(z-R) :=
    (div_le_iff₀ gap).mp ((le_max_right _ _).trans hC.le)
  have aux (d : ℕ) : (Recipe.time R H (fun a => K*(q^a)^2) d : ℝ) ≤ C*z^d := by
    induction d with
    | zero => simpa only [Recipe.time,pow_zero,mul_one] using lo
    | succ d ih =>
      have hn : 1 ≤ z^d := one_le_pow₀ hz
      have sm : ((q:ℝ)^d)^2 ≤ z^d := by
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        exact pow_le_pow_left₀ (by positivity) hqz d
      rw [Recipe.time,pow_succ z]
      push_cast
      calc
        _ ≤ H*z^d + R*((K:ℝ)*z^d + C*z^d + 2*z^d) := by
          have h₂ := mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)
          have h₁ := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) H)
          rw [mul_one] at h₂ h₁
          gcongr
        _ = (H+R*((K:ℝ)+2))*z^d + R*C*z^d := by ring
        _ ≤ C*(z-R)*z^d + R*C*z^d := by gcongr
        _ = _ := by ring
  refine ⟨C,fun d => ?_⟩
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (d:ℝ),
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact aux d

theorem pad_side {q n : ℕ} (hq : 1 < q) (hn : 0 < n) : q ^ Nat.clog q n ≤ q * n := by
  by_cases h : 1 < n
  · have e : (Nat.clog q n).pred + 1 = Nat.clog q n := Nat.succ_pred_eq_of_pos (Nat.clog_pos hq h)
    have u := Nat.mul_le_mul_left q (Nat.pow_pred_clog_lt_self hq h).le
    rwa [← pow_succ',e] at u
  · have e : Nat.clog q n = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow hq).mpr (by simp; omega))
    rw [e,pow_zero]
    exact Nat.mul_pos (by omega) hn

theorem padded_bound {q R : ℕ} {s : ℝ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hr : (R:ℝ) < (q:ℝ)^s) (H K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      (Recipe.time R H (fun a => K*(q^a)^2) (Nat.clog q n) : ℝ) ≤ C*(n:ℝ)^s := by
  obtain ⟨B,hB⟩ := recurrence_bound hq hs hr H K
  obtain ⟨C,hC⟩ := exists_nat_gt ((B:ℝ)*(q:ℝ)^s)
  refine ⟨C,fun n hn => (hB _).trans ?_⟩
  have h₀ : (0:ℝ) ≤ s := by linarith
  have hle : ((q^Nat.clog q n:ℕ):ℝ) ≤ q*(n:ℝ) := by exact_mod_cast pad_side hq hn
  calc
    _ ≤ B * ((q:ℝ)*n)^s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle h₀) (by positivity)
    _ = ((B:ℝ)*(q:ℝ)^s)*(n:ℝ)^s := by
      rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (by positivity)

/-! Padding is executed by looping over the size and tabulating zero-default
input copies. No primitive computes a logarithm or raises to a variable power. -/
section
open Finset
variable {F : Type} [Field F] [DecidableEq F] {q h : ℕ}

abbrev Shape := (ℕ × ℕ) × ℕ

def bump (q h n : ℕ) (a : Shape) : Shape :=
  if a.1.1 < n then ((a.1.1*q,a.1.2*h),a.2+1) else a

def sizesFor (q h n : ℕ) : Shape :=
  ((q ^ Nat.clog q n,h ^ Nat.clog q n),Nat.clog q n)

theorem size_scan (hq : 1 < q) (h n : ℕ) : scan ((1,1),0)
    (fun _ => bump q h n) n = sizesFor q h n := by
  have aux (m : ℕ) : scan ((1,1),0) (fun _ => bump q h n) m =
      ((q ^ min m (Nat.clog q n),h ^ min m (Nat.clog q n)),min m (Nat.clog q n)) := by
    induction m with
    | zero => simp [scan]
    | succ m ih =>
      rw [scan,ih]
      by_cases hm : m < Nat.clog q n
      · have h₀ := (Nat.lt_clog_iff_pow_lt hq).mp hm
        rw [min_eq_left hm.le,min_eq_left hm]
        simp only [bump,h₀,ite_true,pow_succ]
      · have h₁ := Nat.le_pow_clog hq n
        rw [min_eq_right (by omega : Nat.clog q n ≤ m),
          min_eq_right (by omega : Nat.clog q n ≤ m+1)]
        simp [bump,Nat.not_lt.mpr h₁]
  have hs : Nat.clog q n ≤ n :=
    (Nat.clog_le_iff_le_pow hq).mpr (Nat.lt_pow_self hq).le
  rw [aux,min_eq_right hs]
  rfl

theorem size_code (F : Type) [Field F] [DecidableEq F] (hq : 1 < q) (h : ℕ) :
    ∃ C, Computes F (sizesFor q h) (fun n => C*(n+1)) := by
  have t := Fixed.var (F := F) (X := (ℕ × ℕ) × Shape)
  have y := t.snd
  have test := y.fst.fst.lt t.fst.fst
  have step := ((y.fst.fst.times (.num q)).pair (y.fst.snd.times (.num h))).pair
    (y.snd.inc (.num 1))
  have body : Fixed F (fun u : (ℕ × ℕ) × Shape => bump q h u.1.1 u.2) :=
    Fixed.by_test test step y
  have init : Fixed F (fun _ : ℕ => ((1,1),0) : ℕ → Shape) :=
    ((Fixed.num 1).pair (.num 1)).pair (.num 0)
  obtain ⟨a,ha⟩ := init
  obtain ⟨b,hb⟩ := body
  have loop := (Computes.var (F := F) (X := ℕ)).iterate ha hb
    (t := fun _ => b) (fun _ _ _ _ => le_rfl)
  exact ⟨a+b+3, (loop.congr (size_scan hq h)).mono (by intro n; ring_nf; omega)⟩

def padded (q h : ℕ) (x : Job F) : Job F × ℕ :=
  let a := sizesFor q h x.1.1
  ((a.1,rectangle x.1.1 x.1.2 x.2.1,rectangle x.1.2 x.1.1 x.2.2),a.2)

theorem padded_code (F : Type) [Field F] [DecidableEq F] (hq : 1 < q) (h : ℕ) :
    ∃ C, Computes F (padded (F := F) q h)
      (fun x => C*(x.1.1+1)*(x.1.2+1)) := by
  have x := Fixed.var (F := F) (X := Job F)
  have t := Fixed.var (F := F) (X := (Job F × ℕ) × ℕ)
  obtain ⟨a,A⟩ := Fixed.rectangle x.fst.fst x.fst.snd
    ((t.fst.fst.snd.fst.get t.fst.snd).get t.snd)
  obtain ⟨b,B⟩ := Fixed.rectangle x.fst.snd x.fst.fst
    ((t.fst.fst.snd.snd.get t.fst.snd).get t.snd)
  obtain ⟨d,D⟩ := size_code F hq h
  have dims := ((Computes.left (F := F) (X := ℕ × ℕ) (Y := Grid F × Grid F)).seq
    Computes.left).seq D
  have prep := dims.pair (A.pair B)
  let proj : Code F (Shape × Grid F × Grid F) (Job F × ℕ) :=
    .pair (.pair (.seq .fst .fst) .snd) (.seq .fst .snd)
  have pr : Computes F (fun y : Shape × Grid F × Grid F => ((y.1.1,y.2),y.1.2))
      (fun _ => 0) := ⟨proj,fun _ => ⟨rfl,le_rfl⟩⟩
  refine ⟨a+b+d,(prep.seq pr).mono ?_⟩
  intro y
  ring_nf
  omega

omit [DecidableEq F] in
theorem dot_padded (X Y : Grid F) (n b l i j : ℕ) (hi : i < n) (hj : j < n) (hb : b ≤ l) :
    dot (rectangle n b X) (rectangle b n Y) l i j = dot X Y b i j := by
  unfold dot
  rw [Fin.sum_univ_eq_sum_range (fun k => rectangle n b X i k * rectangle b n Y k j),
      Fin.sum_univ_eq_sum_range (fun k => X i k * Y k j)]
  calc
    _ = ∑ k ∈ range b, rectangle n b X i k * rectangle b n Y k j := by
      symm
      apply sum_subset (range_mono hb)
      intro a _ h
      have le : b ≤ a := Nat.le_of_not_lt (fun ha => h (mem_range.mpr ha))
      simp [rectangle,hi,le]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [rectangle_in _ hi (mem_range.mp hk),rectangle_in _ (mem_range.mp hk) hj]

omit [DecidableEq F] in
theorem padded_valid (q h : ℕ) (x : Job F) :
    Formula.valid q h (padded q h x).2 (padded q h x).1 := ⟨rfl,rfl⟩

end

end NR53
