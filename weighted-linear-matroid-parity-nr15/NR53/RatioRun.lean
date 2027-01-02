import NR53.RatioEquation
import NR53.Magnitude

/-! The forest depth uses the number of input records. Large and nonconsecutive addresses require no dense initialization. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ratio
open Finset
variable {F X V : Type} [Field F] [DecidableEq F] {i j k n d r : ℕ}
    {U : Finset ℕ} {I : Type*} {T : I → ℝ}

def endpoints (f : V → Line F) (l : List V) :=
  ((l.map (fun v => (f v).1.1)) ++ (l.map (fun v => (f v).2.1))).toFinset

def depth (b : ℕ) := logFactor (2*b)+1
def basis (f : V → Line F) (l : List V) := selectedList (depth l.length) f l
def bill (b : ℕ) : ℝ := ((b:ℝ)+1)*depth b

omit [Field F] [DecidableEq F] in
theorem endpoints_cover (f : V → Line F) (l : List V) :
    Covers (endpoints f l) f l := by
  intro v m
  exact ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem m)),
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem m))⟩

omit [Field F] [DecidableEq F] in
theorem endpoints_depth (f : V → Line F) (l : List V) :
    logFactor (endpoints f l).card < depth l.length := by
  apply Nat.lt_succ_of_le
  apply logFactor_mono
  unfold endpoints
  exact (List.toFinset_card_le _).trans (by simp [two_mul])

theorem log_le (b : ℕ) : (depth b:ℝ) ≤ bill b :=
  le_mul_of_one_le_left (by positivity) (by simp)

theorem low (b : ℕ) : 1 ≤ (depth b:ℝ) := by simp [depth]

theorem budget : Budget bill := fun b => (low b).trans (log_le b)

theorem paid_depth (l : I → ℕ) :
    Paid F l (fun i => depth (l i)) (fun i => bill (l i)) := by
  let z := Fixed.var (F := F) (X := ℕ)
  have h : Budget (fun i => bill (l i)) := fun i => budget _
  have a := (((Fixed.num 2).times z).asInt.paid l h).seq
    (paid_log F (fun i => 2*l i) h
      (fun i => le_trans (Nat.cast_le.mpr (Nat.le_succ _)) (log_le (l i))))
  exact a.thenFixed (Fixed.var.inc (.num 1)) h

end NR53.Ratio
