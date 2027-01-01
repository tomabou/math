import FastLDMI.MM.Correct
import FastLDMI.MM.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Basic

/-!
The finite table is independent of the field and every input dimension.
Any strict margin in its rank exponent pays for the entire recursion tree,
including coefficient construction and the stack of loop bounds.
-/

namespace FastLDMI.MM

variable {s : Seed} {x y z t C : ℝ}

/-- `x,y,z` are the row, column and inner exponents in that order. -/
structure Format (s : Seed) (x y z t : ℝ) : Prop where
  identity : Identity s.tables
  areas : Areas s.a s.b s.c s.rank
  rows : ⌈(s.base : ℝ)^x⌉₊ ≤ s.a
  cols : ⌈(s.base : ℝ)^y⌉₊ ≤ s.b
  inner : ⌈(s.base : ℝ)^z⌉₊ ≤ s.c
  gap : (s.rank : ℝ) < (s.base : ℝ)^t

/-- A uniform guarantee on the executable program. Both output and time
are projections of `s.run` on the indicated inputs. -/
structure Certified (s : Seed) (x y z t C : ℝ) : Prop where
  pos : 0 < C
  valid : ∀ {F : Type} [CommRing F] {N m n k : ℕ},
    1 ≤ N → m ≤ ⌈(N : ℝ)^x⌉₊ → n ≤ ⌈(N : ℝ)^y⌉₊ → k ≤ ⌈(N : ℝ)^z⌉₊ →
    ∀ (X : Mat F m k) (Y : Mat F k n),
    (s.run N X Y).value = product X Y ∧
      ((s.run N X Y).cost : ℝ) ≤ C * (N : ℝ)^t

/-- Solve the exact recurrence, including the shape stack. -/
theorem Counts.geometric {a b c r : ℕ} (g : Areas a b c r) {u : ℝ}
    (hu : (r : ℝ) < u) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℕ, (budget a b c r h : ℝ) ≤ B * u^h := by
  let D := (overhead a b c r : ℝ)
  let B := max (96 : ℝ) (D / (u-r))
  have hB : 96 ≤ B := le_max_left _ _
  have step : (r : ℝ) * B + D ≤ B * u := by
    have h : D ≤ B * (u-r) := (div_le_iff₀ (sub_pos.mpr hu)).mp (le_max_right _ _)
    linarith only [h]
  have hp : 0 ≤ u := (Nat.cast_nonneg r).trans hu.le
  refine ⟨B, by linarith only [hB], ?_⟩
  intro h
  induction h with
  | zero => simpa [budget, kernel] using hB
  | succ h ih =>
    have hr : (r : ℝ)^h ≤ u^h := pow_le_pow_left₀ (Nat.cast_nonneg _) hu.le _
    have hD : 0 ≤ D := Nat.cast_nonneg _
    calc
      _ ≤ (r : ℝ) * (budget a b c r h : ℝ) + D * (r : ℝ)^h := by
        unfold D
        exact_mod_cast recurrence g h
      _ ≤ (r : ℝ) * (B * u^h) + D * u^h :=
        add_le_add (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hr hD)
      _ = ((r : ℝ) * B + D) * u^h := by ring
      _ ≤ B * u * u^h := mul_le_mul_of_nonneg_right step (pow_nonneg hp _)
      _ = B * u^(h+1) := by rw [pow_succ', mul_assoc]

private theorem swap_power (q h : ℕ) (u : ℝ) :
    (((q^h : ℕ) : ℝ))^u = ((q : ℝ)^u)^h := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (h : ℝ),
    Real.rpow_mul_natCast (by positivity)]

private theorem covered {q a h N : ℕ} (hx : 0 ≤ x)
    (ha : ⌈(q : ℝ)^x⌉₊ ≤ a) (hN : N ≤ q^h) :
    ⌈(N : ℝ)^x⌉₊ ≤ a^h := by
  apply Nat.ceil_le.mpr
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) hx).trans ?_
  rw [swap_power, Nat.cast_pow]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.ceil_le.mp ha) _

private theorem scale_power {q h N : ℕ} (ht : 0 ≤ t) (hN : q^h ≤ q*N) :
    ((q : ℝ)^t)^h ≤ (q : ℝ)^t * (N : ℝ)^t := by
  rw [← swap_power, ← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) ht

theorem Format.certify (g : Format s x y z t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) : ∃ C : ℝ, Certified s x y z t C := by
  obtain ⟨B,hB,hbound⟩ := Counts.geometric g.areas g.gap
  let L := ((Counts.startup s.tables + 277 : ℕ) : ℝ)
  let u := (s.base : ℝ)^t
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hu : 0 < u := (Nat.cast_nonneg s.rank).trans_lt g.gap
  have hc : 0 < B + L := add_pos_of_pos_of_nonneg hB hL
  refine ⟨(B + L) * u, mul_pos hc hu, ?_⟩
  intro F inst N m n k hN hm hn hk X Y
  let h := (Dimensions.build s.a s.b s.c s.base s.base_ge N).value.height
  obtain ⟨hlo,hhi⟩ := Dimensions.build_height (a := s.a) (b := s.b) (c := s.c) s.base_ge hN
  have hm' : m ≤ s.a^h := hm.trans (covered hx g.rows hlo.le)
  have hn' : n ≤ s.b^h := hn.trans (covered hy g.cols hlo.le)
  have hk' : k ≤ s.c^h := hk.trans (covered hz g.inner hlo.le)
  have hr : (s.rank : ℝ)^h ≤ u^h :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) g.gap.le _
  refine ⟨s.value_eq g.identity N X Y hm' hn' hk', ?_⟩
  calc
    _ ≤ (Counts.budget s.a s.b s.c s.rank h : ℝ) + L * (s.rank : ℝ)^h := by
      unfold L
      exact_mod_cast s.cost_le g.areas N X Y hm' hn' hk'
    _ ≤ B * u^h + L * u^h :=
      add_le_add (hbound h) (mul_le_mul_of_nonneg_left hr hL)
    _ = (B+L) * u^h := (add_mul _ _ _).symm
    _ ≤ (B+L) * (u * (N : ℝ)^t) :=
      mul_le_mul_of_nonneg_left (scale_power ht hhi) hc.le
    _ = _ := (mul_assoc _ _ _).symm

theorem Certified.square_run {ε : ℝ} (g : Certified s 1 1 1 (9/4 + ε) C)
    {F : Type} [CommRing F] {N : ℕ} (hN : 1 ≤ N) (A B : Mat F N N) :
    (s.run N A B).value = product A B ∧
      ((s.run N A B).cost : ℝ) ≤ C * (N : ℝ)^(9/4 + ε) := by
  have h : N ≤ ⌈(N : ℝ)^(1 : ℝ)⌉₊ := by simp
  exact g.valid hN h h h A B

end FastLDMI.MM
