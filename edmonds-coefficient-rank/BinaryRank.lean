import AlgorithmCounters
import BinaryInput
import SCBinaryBackend

/-!
# Rational rank on explicit input bits

The program charged here accepts a normal binary encoding of the
input and uses the certified Boolean circuits for rational arithmetic.
Index operations and individual cell reads and writes still have the
costs of the high-level model. This program returns the same number as
the direct arithmetic program, even without the rank promise.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Algorithm

local instance : Height (ZMod 2) := trivialHeight (ZMod 2)

variable {r c n w d : ℕ}

abbrev BinaryAlgorithm :=
  ∀ (r c n w : ℕ), Code (ZMod 2) (Input r c n (Binary.Input.Cell w)) ℕ

def binaryCost (s : Budget d) (L r c n w : ℕ) :=
  let b := directCost s L r c n w
  Binary.Input.cost r c n (w+b) + b * Binary.simCost (w+b)

def binaryProgram (s : Budget d) (L : ℕ) : BinaryAlgorithm := fun r c n w =>
  let B := w + directCost s L r c n w
  let prep := Binary.Input.program r c n w B
  let search := (certDirect (F := ℚ) (r := r) (c := c) (n := n) s L w).lower (Binary.backend B)
  .seq prep search.code

/-- Even the unchosen branches of this program contain no field instructions. -/
theorem binary_noField (s : Budget d) (L r c n w : ℕ) :
    (binaryProgram s L r c n w).NoField := by
  let B := w + directCost s L r c n w
  have pad := (Binary.Input.pad w B).gates.noField
  have mat : (Binary.Input.matrix r c w B).NoField := ⟨trivial,pad⟩
  have coeff : (Binary.Input.coeff r c n w B).NoField := ⟨trivial,mat⟩
  have prep : (Binary.Input.program r c n w B).NoField :=
    ⟨⟨trivial,mat⟩,⟨trivial,coeff⟩,trivial⟩
  let job := (certDirect (F := ℚ) (r := r) (c := c) (n := n) s L w).lower (Binary.backend B)
  exact ⟨prep,job.noField (Binary.backend_noField B)⟩

theorem binary_spec (s : Budget d) (L : ℕ) {p : Input r c n ℚ} (hp : InputBits w p) :
    let x := Binary.Input.input w p
    let z := runField (binaryProgram s L r c n w) x
    z.value = ((directProgram s L ℚ r c n).run p).value ∧
    z.steps ≤ binaryCost s L r c n w ∧ fieldCounters (binaryProgram s L r c n w) x z := by
  let b := directCost s L r c n w
  let B := w+b
  let a := Binary.Input.program r c n w B
  let x := Binary.Input.input w p
  let u := (certDirect (F := ℚ) (r := r) (c := c) (n := n) s L w).lower (Binary.backend B)
  have t := Binary.Input.spec hp (Nat.le_add_right w b)
  have h := u.spec (Nat.le_add_left b w) p hp.height (a.run x).value t.ok
  have same := (direct_spec s L w hp.height).1
  have z := seq_record a u.code x ((directProgram s L ℚ r c n).run p).value
    (Binary.Input.cost r c n B) (b*Binary.simCost B) t.time (same.trans h.ok) h.time
  exact ⟨z.1,z.2,counters_of_safe ((Binary.Input.safe r c n w B).seq u.safe)
    ⟨fun _ _ => trivial,fun _ _ _ => trivial⟩⟩

theorem poly_binaryCost {Y : Type} {size R C N W : Y → ℕ} (s : Budget d) (L : ℕ)
    (hr : PBound size R) (hc : PBound size C) (hn : PBound size N) (hw : PBound size W) :
    PBound size (fun y => binaryCost s L (R y) (C y) (N y) (W y)) := by
  have b := poly_directCost s L hr hc hn hw
  exact (Binary.Input.cost_poly hr hc hn (hw.add b)).add (b.mul (Binary.simCost_poly (hw.add b)))

/-- The bit simulation is tied to the value of the very same arithmetic
run whose intermediate heights are bounded. The program takes only the
matrix inputs in their signed binary encoding. The cost includes the
preparatory computation on the public dimensions. -/
def BinaryRun (alg : BinaryAlgorithm) (plan : Header.Plan) (w : ℕ) (p : Input r c n ℚ)
    (z : Outcome ℕ) (B : ℕ) : Prop :=
  let x := Binary.Input.input w p
  let a := alg r c n w
  ∃! y : Outcome ℕ, runField a x = y ∧ y.value = z.value ∧
    (plan.binaryRun r c n w).steps + y.steps ≤ B ∧ fieldCounters a x y

theorem binary_run (s : Budget d) (L : ℕ) {p : Input r c n ℚ} (hp : InputBits w p)
    {plan : Header.Plan} {B : ℕ}
    (bound : (plan.binaryRun r c n w).steps + binaryCost s L r c n w ≤ B) :
    BinaryRun (binaryProgram s L) plan w p ((directProgram s L ℚ r c n).run p) B := by
  have u := binary_spec s L hp
  exact ⟨_,⟨rfl,u.1,(Nat.add_le_add_left u.2.1 _).trans bound,u.2.2⟩,fun _ e => e.1.symm⟩

end BoundedRank.Algorithm
