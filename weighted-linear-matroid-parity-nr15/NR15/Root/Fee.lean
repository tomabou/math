import NR15.Root.Grants

/-! Sum of actual rectangle prices over repeated requests. Counts are
in the dimensions of the black side. The extra long-side factor is
paid only once. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open NR53 Real
variable {R G W n m w b : ℕ} {q p ε : ℝ}

theorem band_count (hb : 0 < b) (hw : 0 < w) (le : n ≤ b*w) :
    Bands.count n w ≤ 2*b := by
  have x : n/w ≤ b := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self n w).trans le) hw
  unfold Bands.count; omega

def total (b R : ℕ) (p ε : ℝ) :=
  32*(b:ℝ) * logFactor R * (R:ℝ)^(p+ε)

theorem total_nonneg (b R : ℕ) (p ε : ℝ) : 0 ≤ total b R p ε := by unfold total; positivity

theorem price_le (hr : 1 < R) (hg : 0 < G) (k : Kind) (b : ℕ) (p ε : ℝ) :
    (calls R G k:ℝ) * (2*b*single R (k.frequency (level R G)) p ε) ≤
      total b R p ε := by
  have pr : (0:ℝ) < R := by positivity
  have a := call_bound hr hg k
  let d := k.frequency (level R G)
  unfold single
  apply (mul_le_mul_of_nonneg_right a (by positivity)).trans_eq
  unfold total
  calc
    _ = 32*b*(logFactor R:ℝ)*((R:ℝ)^d*(R:ℝ)^(p-d+ε)) := by unfold d; ring
    _ = _ := by rw [← rpow_add pr,show d+(p-d+ε) = p+ε by ring]

theorem sum_one {J : Type*} (s : Finset J) (k : Kind) (rows widths : J → ℕ)
    (hr : 1 < R) (hg : 0 < G) (hb : 0 < b)
    (small : ∀ j ∈ s, 0 < widths j ∧ rows j ≤ b*widths j)
    {d : ℕ} (num : s.card ≤ d*calls R G k) (p ε : ℝ) :
    ∑ j ∈ s, fee k R G (rows j) (widths j) p ε ≤ d*total b R p ε := by
  let unit := 2*b*single R (k.frequency (level R G)) p ε
  have pos : 0 ≤ unit := by unfold unit single; positivity
  calc
    _ ≤ ∑ _ ∈ s, unit := Finset.sum_le_sum fun j hj => by
      have z := small j hj
      unfold fee unit
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast band_count hb z.1 z.2)
        (by unfold single; positivity)
    _ = s.card*unit := by simp
    _ ≤ ((d:ℝ)*calls R G k)*unit :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast num) pos
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (price_le hr hg k b p ε) (by positivity)

def envelope (b R G W : ℕ) (ε : ℝ) :=
  32*(b:ℝ)*R*logFactor R*(R:ℝ)^ε*((R:ℝ)*√(G:ℝ)+√(R:ℝ)*W)

theorem cover_light (hr : 1 < R) (hg : 0 < G) (hw : 0 < W) (b : ℕ) (ε : ℝ) :
    total b R (price (level R G) (width R W)) ε ≤ envelope b R G W ε := by
  unfold total envelope
  rw [rpow_add (by positivity : (0:ℝ)<R)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_price hr hg hw) (by positivity)) (by positivity)).trans_eq
  ring

theorem cover_medium (hr : 1 < R) (hg : 0 < G) (b : ℕ) (ε : ℝ) :
    total b R (2+level R G/2) ε = envelope b R G 0 ε := by
  have pr : (0:ℝ) < R := by positivity
  have r : (R:ℝ)^(level R G/2) = √(G:ℝ) := by
    rw [div_eq_mul_one_div,rpow_mul pr.le,pow_level hr hg,sqrt_eq_rpow]
  unfold total envelope
  rw [rpow_add pr,rpow_add pr,r,Real.rpow_two,Nat.cast_zero]
  ring

theorem lanes {N : ℕ} (hr : 0 < R) (hn : R ≤ N) :
    0 < Bands.count N R ∧ N ≤ Bands.count N R * R ∧ Bands.count N R * R ≤ 2*N :=
  ⟨Bands.count_pos ..,Bands.cover N hr,Bands.modest hr hn⟩

theorem bound {N : ℕ} (hr : 0 < R) (hn : R ≤ N) (G W : ℕ) (ε : ℝ) :
    envelope (Bands.count N R) R G W ε ≤
      64*(N:ℝ)*logFactor R*(R:ℝ)^ε*((R:ℝ)*√(G:ℝ)+√(R:ℝ)*W) := by
  have z : (Bands.count N R:ℝ)*R ≤ 2*(N:ℝ) := by exact_mod_cast (lanes hr hn).2.2
  rw [envelope,mul_assoc 32]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
  linarith

end NR15.Root.Short
