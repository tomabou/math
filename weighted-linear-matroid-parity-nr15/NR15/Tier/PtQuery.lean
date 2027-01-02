import NR15.Tier.PsFactory
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}

variable {D : I → ℕ}

def logTime (k : ℕ) := (logFactor k:ℝ)
theorem logTime_one (k : ℕ) : 1 ≤ logTime k := Nat.one_le_cast.mpr (logFactor_pos _)

def cycleTime (n k D : ℕ) : ℝ :=
  ((n:ℝ)+k+1)*(logTime k + logTime D)

def batchTime (n k d D : ℕ) : ℝ := (4*(d:ℝ)+3)*cycleTime n k D


theorem cycle_bounds (n k D : ℕ) :
    (n:ℝ)+k+1 ≤ cycleTime n k D ∧
    (n:ℝ) * logTime k ≤ cycleTime n k D ∧
    (n:ℝ) * logTime D ≤ cycleTime n k D := by
  have a := logTime_one k
  have b := logTime_one D
  unfold cycleTime
  refine ⟨le_mul_of_one_le_right (by positivity) (by linarith),?_,?_⟩
  · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

theorem cycle_one (n k D : ℕ) : 1 ≤ cycleTime n k D :=
  le_trans (le_add_of_nonneg_left (by positivity)) (cycle_bounds ..).1

theorem batch_one (n k d D : ℕ) : 1 ≤ batchTime n k d D :=
  one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg (α:=ℝ) d)]) (cycle_one ..)

abbrev StartProbe := ((Hints × Ids) × ℕ) × ℕ

theorem paid_firstAt (x : I → StartProbe) :
    Paid F x (fun i => firstAt (x i).1.1 (x i).1.2 (x i).2)
      (fun i => logTime (x i).1.1.1.1) := by
  have f : Fixed F (fun v : StartProbe × ℕ =>
      window v.1.1.1 v.1.1.2 v.1.2 v.2) := by
    dsimp only [window,prior]
    wireStep
  have z := Bisect.paid (a:=x) (f:=fun i => window (x i).1.1 (x i).1.2 (x i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) Fixed.var.fst.fst.fst.fst
    (f.paid (fun j : I × ℕ => (x j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at z
  exact z

theorem paid_crossing (x : I → Sweep) :
    Paid F x (fun i => crossing (x i)) (fun i => logTime (x i).1) := by
  have f : Fixed F (fun v : Sweep × ℕ => trigger v.1 v.2) := by
    dsimp only [trigger]
    wireStep
  have z := Bisect.paid (a:=x) (f:=fun i => trigger (x i))
    (T:=fun _ => 1) (fun _ => le_rfl) Fixed.var.fst
    (f.paid (fun j : I × ℕ => (x j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at z
  have q : Fixed F (fun a : Sweep × ℕ =>
      if a.1.2.2 = a.1.2.1 a.2 + a.1.2.1 a.2 then a.2 else a.1.1) := by wireStep
  exact (Paid.input.pair z).thenFixed q (fun _ => logTime_one _)

theorem paid_clock (x : I → Hints) (b : Budget T) (v : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => clock (x i)) T := by
  exact Fixed.var.fst.payScan (Fixed.int 0).empty
    (show Fixed F (fun y : (Hints × ℕ) × Mem ℤ =>
      store y.2 (y.1.2+1) (y.2 y.1.2 + (y.1.1.2 y.1.2).2.2.2.1)) by wireStep) x b v

end Segments
end Fast
end NR53.Recovery.Mid.Fir
