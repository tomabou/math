import WLMI.ColorHeight.Prefix

/-! # A common denominator for each generated thin product -/
noncomputable section
namespace WLMI.Weave.CommonProduct
open ColorHeight History Twin BodyHeight WeightBits
variable {l m n w t b : ℕ} (p : CommonProduct l m n w t)

def raw : Twin.Tree := tree (p.get (world ℚ)).code.program

/-- A product's controlling real operands are bounded by its public time
budget. This includes arbitrary raw arguments and arbitrary interruption. -/
theorem safe : ∃ k ≤ 2*t+1, ColorHeight.Safe k p.raw := p.real_control

theorem clocked : Clocked p.raw := by
  intro x L e R h
  rw [Nat.zero_add]
  exact p.real_prefix x L e R h

def args (s : Flag.Alphabet ℚ l) (A : Tab ℚ m n) (B : Tab ℚ n w) : V :=
  let I := base (@Eq ℚ)
  (pair (vec (Fin l) I) (pair (vec (Fin m) (vec (Fin n) I))
    (vec (Fin n) (vec (Fin w) I)))).repr (s,A,B)

theorem args_bound (s : Flag.Alphabet ℚ l) (A : Tab ℚ m n) (B : Tab ℚ n w) :
    RealLeaves 1 b (args s A B) := by
  change RealLeaves _ _ (.prod (.array (fun i => includeScalar ℚ ℚ (s i)))
    (.prod (.array (fun i => .array (fun j => includeScalar ℚ ℚ (A i j))))
      (.array (fun i => .array (fun j => includeScalar ℚ ℚ (B i j))))))
  simp only [includeScalar_self]
  exact .prod (.array fun _ => .field) (.prod (.array fun _ => .array fun _ => .field)
    (.array fun _ => .array fun _ => .field))

/-- No correctness hypothesis on the input alphabet is needed. -/
theorem trace (s : Flag.Alphabet ℚ l) (A : Tab ℚ m n) (B : Tab ℚ n w) :
    RealRun (observe p.raw (args s A B)) ((2*t+1)+t*(2*t+3)) := by
  obtain ⟨k,hk,h⟩ := p.safe
  have g := (p.paired (world ℚ) (world ℚ) (base (@Eq ℚ))).1
  have hrun := ColorHeight.Safe.no_weight_inputs (p:=(p.get (world ℚ)).code) h g
    (s,A,B) (args_bound s A B)
  apply hrun.mono
  exact Nat.add_le_add hk (Nat.mul_le_mul_left _ (by omega))

end WLMI.Weave.CommonProduct
