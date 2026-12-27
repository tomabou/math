import WLMI.History.Nonlinear
import WLMI.ReportRun

/-! # Explicit binary input size and correspondence with the end-to-end run -/
noncomputable section
namespace WLMI.History
open Twin WeightBits Setup
variable {k r n : ℕ}

def enumerate (A : Tab ℚ r n) := (List.ofFn (fun i => List.ofFn (A i))).flatten

theorem mem_enumerate (A : Tab ℚ r n) (i : Fin r) (j : Fin n) : A i j ∈ enumerate A :=
  List.mem_flatten.mpr ⟨List.ofFn (A i), List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

def matrixBits (A B : Tab ℚ r n) := ((enumerate A ++ enumerate B).map bits).sum

/-- One marker per row, one per column, then numerator and denominator
lengths. Signs and delimiters change this size by a constant factor. -/
def inputBits (A B : Tab ℚ r n) (w : Fin n → ℚ) :=
  1 + r + n + matrixBits A B + weightBits w

theorem matrix_common (A B : Tab ℚ r n) :
    WeightBits.Common (enumerate A ++ enumerate B) (matrixBits A B) :=
  Common.of_budgets _ bits fun x _ => height_bits x

def start (k : ℕ) (A B : Tab ℚ r n) : WeightBits.State k where
  den := (matrix_common A B).choose
  bound := k + matrixBits A B
  pos := (matrix_common A B).choose_spec.1
  small := (matrix_common A B).choose_spec.2.1.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  base := Nat.le_add_right ..

theorem field_tape (s : WeightBits.State k) (D : Draw) (ξ : D.Space) :
    (fields k).Good s (D.load ξ) := by
  change FieldAt s.den s.bound _
  induction D with
  | empty => exact .unit
  | fair => exact .bit
  | pair _ _ ih ik => exact .prod (ih ξ.1) (ik ξ.2)
  | array _ _ ih => exact .array fun i => ih (ξ i)

theorem start_fields (k : ℕ) (A B : Tab ℚ r n) (w : Fin n → ℚ) (D : Draw) (ξ : D.Space) :
    (fields k).Good (start k A B) (.prod (inputValue (input A B w)) (D.load ξ)) := by
  refine (fields k).prod ?_ (field_tape _ D ξ)
  refine FieldAt.prod (.array fun i => .array fun j => .field ?_)
    (.prod (.array fun i => .array fun j => .field ?_) (.array fun _ => .real))
  · exact ((matrix_common A B).choose_spec.2.2 _ (List.mem_append_left _ (mem_enumerate A i j))).mono
      (Nat.le_add_left ..)
  · exact ((matrix_common A B).choose_spec.2.2 _ (List.mem_append_right _ (mem_enumerate B i j))).mono
      (Nat.le_add_left ..)

def body (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) : Journal V :=
  let c := (p.run (r,n)).1
  observe c.2 (.prod (inputValue x) (c.1.load ξ))

theorem body_cost (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) :
    (run p x ξ).2 = (p.run (r,n)).2 + ((p.run (r,n)).1.1.source.cost + 1
      + (body p x ξ).erase.eval.2) + ioTime r n := by
  rw [run_cost, steps_eval]
  simp only [body, erase_observe, Model.addCost]

theorem body_output (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) :
    (run p x ξ).1 =
      (Readout.emit r n (body p x ξ).erase.eval.1).eval.1 := by
  simp only [run, Ingest.load_eval, drive_input, steps_eval, Model.addCost, body, erase_observe]

theorem record_count (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) :
    (SetupBits.history p (r,n)).length + (body p x ξ).events.length ≤ (run p x ξ).2 := by
  have h := SetupBits.history_length p (r,n)
  have g := (body p x ξ).length_le
  rw [body_cost]
  omega

end WLMI.History
