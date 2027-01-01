import FastLDMI.ReductionShape
import FastLDMI.ReductionSigned
import FastLDMI.ReductionExec

/-!
# Composition with a signed completed-pair solver

A fixed-cost initialization, the concrete quadratic front and back programs,
and the signed solver are invoked in order. Exact output and exact operation
count refer to a single execution at each step. In particular the theorem does
not choose the optimum or the duration of the signed solver.
-/

namespace FastLDMI.Reduction.Physical
open LDMI Finset
open Padding.Edit

set_option synthInstance.maxSize 1600
set_option maxHeartbeats 1600000

abbrev Stage (n x y : ℕ) (K : Type) :=
  Scaling.Task (Scaling.Arg (X n x y K) (labels n x y)) (Bits n x y)

variable {n x y cap W : ℕ} {K : Type}

def setupCost := 12012 * 936^2
def totalCost := setupCost + Reduction.overhead

private theorem initialize_one {A B : Type} {r : Scaling.Task (ℚ × A) B}
    {a : A} {spec : B → Prop} {k : ℕ}
    (v : Splice.Verified r (1,a) spec k) :
    Splice.Verified (Signed.withOne r) a spec (k+5) := by
  obtain ⟨⟨⟨b,t⟩,ran,uniq⟩,correct⟩ := v
  constructor
  · refine ⟨(b,t+5),(Signed.withOne_iff ..).mpr ⟨t,ran,rfl⟩,?_⟩
    rintro ⟨b',t'⟩ run
    obtain ⟨s,runs,eq⟩ := (Signed.withOne_iff ..).mp run
    have same : (b',s) = (b,t) := uniq _ runs
    cases same
    exact Prod.ext rfl eq
  · intro b' t' run
    obtain ⟨s,runs,rfl⟩ := (Signed.withOne_iff ..).mp run
    exact ⟨(correct _ _ runs).1, Nat.add_le_add_right (correct _ _ runs).2 _⟩

theorem dimension_one (n x y : ℕ) :
    Shape.dimension (t := terms n x y) (i := labels n x y) 1 =
      ((dim n x y : ℤ) : ℚ) := by
  rw [dim_eq]
  simp [Shape.dimension, add_comm]

variable [Field K]

def Solves (r : Stage n x y K) (A : X n x y K) (c : Costs n x y) (cap : ℕ) : Prop :=
  Splice.Verified r (A,dim n x y,c)
    (fun b => Scaling.Minimum (Complete A) c (Scaling.support b)) cap

variable [DecidableEq K]

/-- The relation passed to the original parity wrapper. No dummy coordinates
are external arguments to this relation. They are first computed by the
preparation code using matrix entries, membership tests and scalar weights. -/
def stage (r : Stage n x y K) : Relation n x y K :=
  let w := shape K n x y
  Signed.withOne (Splice.exec w.prepare.code w.finish.code (Signed.view r))

private theorem stage_bound (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    let w := shape K n x y
    w.prepare.code.bound + w.finish.code.bound + 7 + 5 ≤
      setupCost * inputSize n x y ^ 2 := by
  let w := shape K n x y
  let q := scale K ℚ n (x+1) (y+1)
  let N := inputSize n x y
  have d : q.size ≤ 936 * N := by
    change 312 * inputSize n (x+1) (y+1) ≤ 936 * inputSize n x y
    have := aug_size_bound n x y
    omega
  have h := w.prepare.work
  have j := w.finish.work
  change _ ≤ 8200 * q.size^2 at h
  change _ ≤ 3800 * q.size^2 at j
  have e := Nat.mul_le_mul_left 12012 (Nat.pow_le_pow_left d 2)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at e
  have one : 0 < q.size^2 := Nat.pow_pos q.pos
  apply le_trans _ e
  change w.prepare.code.bound + w.finish.code.bound + 7 + 5 ≤ _
  omega

theorem stage_at {P : Parity n x y K} {r : Stage n x y K}
    (hp : Valid P W) (c : Costs n x y) (hc : ∀ i, values P i = (c i : ℚ))
    (run : Solves r (matrix P) c cap) :
    CoreBound (stage r) P (cap + setupCost * inputSize n x y ^ 2) := by
  let w := shape K n x y
  let z : Scaling.Arg (X n x y K) (labels n x y) := (matrix P,dim n x y,c)
  let opt := fun b => Scaling.Minimum (Complete (matrix P)) c (Scaling.support b)
  have view : Splice.Verified (Signed.view r) (Signed.rational z) opt cap := by
    simpa only [Splice.Verified, Signed.view_iff] using
      (show Splice.Verified r z opt cap from run)
  have eq : (matrix P, Shape.dimension (t := terms n x y) (i := labels n x y) 1,
      w.priceArray 1 P) = Signed.rational z := by
    rw [dimension_one, w.prices_one]
    exact Prod.ext rfl (Prod.ext rfl (funext hc))
  rw [← eq] at view
  let a := w.prepare.code
  let b := w.finish.code
  have h := Splice.transfer a b (x := (1,P)) (r := Signed.view r)
    (Spec := opt) (Post := P.Spec) (cap := cap) view
    (fun _ hv => decoded hp (Signed.optimal hc hv)) le_rfl
  obtain ⟨total,spec⟩ := initialize_one h
  refine ⟨total, fun g t exec => ?_⟩
  obtain ⟨correct,small⟩ := spec g t exec
  refine ⟨correct,small.trans ?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (stage_bound K n x y) _

/-- One transfer theorem from completed physical problems to full integer
instances. The middle routine sees only an alternating matrix, a scalar
dimension, and a signed integer array bounded by 1 + dimension times W. -/
theorem transfer {r : Stage n x y K} {J : IntegerInput n x y K} (hj : IsSkew J)
    (run : ∀ A c, ValidInput A c (1 + dim n x y * maxWeight J) → Solves r A c cap) :
    Correct (stage r) J (cap + totalCost * inputSize n x y ^ 2) := by
  have h := valid hj
  obtain ⟨c,eq,spec⟩ := guaranteed h
  have proof := Reduction.transfer_at hj (stage_at h c eq (run _ _ spec))
  rwa [Nat.add_assoc, ← Nat.add_mul] at proof

end FastLDMI.Reduction.Physical
