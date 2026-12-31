import NR53.SweepBlocks
import NR53.SweepRect

/-! Charge every common step at the largest trial time, including the fixed cost of opening a block. Larger live counts amortize unit blocks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds.Sweep
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F}
variable {j : ℕ} {u : ℕ} {v : Grid F}
  {A : I → Launch.Task F} {S : I → State F} {B : I → ℕ} {V : I → Grid F}
  {C : ∀ i, Fin (A i).1.pairs → ℤ}
variable {b : ℕ} {Z : I → State F × Phys.Uncut.RankedGrid F} {z : State F × Phys.Uncut.RankedGrid F} {T : I → ℝ}

def periods (b : ℕ) (x : Launch.Task F) (s : State F) :=
  block b x s + (4*(2*length x s)+2) / block b x s

/-! The actual trial input, with row padding and both scans, is charged at a fixed price per period. -/
section
variable {t : Trial F}

def slab (δ : ℝ) (t : Trial F) :=
  (t.maxRow:ℝ)^δ * (t.unitArea*(logFactor t.maxSpan:ℝ)^3)

theorem slab_nonneg (δ : ℝ) (t : Trial F) : 0 ≤ slab δ t := by
  unfold slab Phase.Trial.unitArea
  positivity

theorem slab_covers (e : 0 < δ) (t : Trial F) : t.unitArea ≤ slab δ t := by
  have a : (1:ℝ) ≤ t.maxRow := by exact_mod_cast t.room.2.2.2.2.2.1
  have h : (1:ℝ) ≤ logFactor t.maxSpan := by exact_mod_cast logFactor_pos _
  have u : 0 ≤ t.unitArea := by unfold Phase.Trial.unitArea;positivity
  exact (le_mul_of_one_le_right u (one_le_pow₀ h)).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow a e.le))

theorem volume_charge {u K N m : ℕ} (e : 0 < δ) (r : K ≤ t.maxRow)
    (n : N ≤ t.maxSpan) (g : u*u ≤ t.maxRow) :
    (((u*u:ℕ):ℝ)^δ)*((m*(K*N)*(logFactor N)^3:ℕ):ℝ) ≤ (m:ℝ)*slab δ t := by
  have a : (((u*u:ℕ):ℝ)^δ) ≤ (t.maxRow:ℝ)^δ :=
    Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr g) e.le
  have w : m*(K*N)*(logFactor N)^3 ≤ m*(t.maxRow*t.maxSpan)*(logFactor t.maxSpan)^3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul r n))
      (Nat.pow_le_pow_left (logFactor_mono n) _)
  refine le_trans (mul_le_mul a (Nat.cast_le.mpr w) (Nat.cast_nonneg _) (by positivity)) ?_
  unfold slab Phase.Trial.unitArea
  push_cast
  exact le_of_eq (by ring)

theorem trial_charge (e : 0 < δ) (q : Stage t.task (Phase.charges t.j t.a) s j) :
    let x := data t.task s
    let u := block (widthAt t.task) t.task s
    Phys.Uncut.moveTime δ (Window.height x u) (Window.columns x u) u (4*(2*length t.task s)+2)
      ≤ (periods (widthAt t.task) t.task s:ℝ) * slab δ t := by
  intro x u
  obtain ⟨r,n,g⟩ := rectangle q
  refine le_trans ?_ (volume_charge (m:=periods (widthAt t.task) t.task s) e r n g)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_left _ _)))) (by positivity)

theorem fee_bound (e : 0 < δ) (q : Stage t.task (Phase.charges t.j t.a) s j) :
    let x := data t.task s
    let u := block (widthAt t.task) t.task s
    Window.fee δ x (Window.height x u) (Window.columns x u) u (2*length t.task s)
      ≤ 5*((periods (widthAt t.task) t.task s:ℝ) * slab δ t) := by
  intro x u
  have p : (1:ℝ) ≤ periods (widthAt t.task) t.task s := by
    exact_mod_cast (show 1 ≤ periods (widthAt t.task) t.task s from
      ((block_bounds (x:=t.task) (s:=s) (width_pos _)).1.trans_le (Nat.le_add_right _ _)))
  have a := (slab_covers e t).trans (le_mul_of_one_le_left (slab_nonneg δ t) p)
  refine (add_le_add (Rounds.box q) (trial_charge e q)).trans ?_
  linarith only [a]

end

end NR53.Branched.Rounds.Sweep
