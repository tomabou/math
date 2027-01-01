import FastLDMI.Audit.ChoiceErase.Program

/-! # Exposing the recursion independently of the type of the correctness proofs

`AtSize` mentions a reference solution in a proof field. The actual recursion
equation below takes an ordinary family of smaller-dimensional procedures.
The charge for the dimension check and the preparation is preserved. -/

namespace FastLDMI.Audit.ChoiceErase
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Global Global.Finder Global.Concrete
open Blocking.Tree.BandInput.Swift (Reader)
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i u N : ℕ} {data : Label m i}

abbrev Smaller (K : Type) (N : ℕ) :=
  ∀ n, n < N → ∀ (m i u : ℕ) (a : Label m i), Geometry m i n u a → Equipment m i K

def smaller (p : Program) (K : Type) [Field K] [DecidableEq K] (N : ℕ) : Smaller K N :=
  fun n _ m i u data h => p.equipment K m i n u data h

def descend (x : Hardware) (v : x.Valid) (r : Smaller K N) (i : ℕ) :
    TS2.Recursive.Logger i K :=
  if z : (Spiral.testSize N i).out = true then
    let h := geometry i v.positive
    let e := r (size i) (of_decide_eq_true z) _ _ _ _ h
    let p := Spiral.prepare x.degree i
    let t := x.controller h p.out e
    fun a b j => ∃ k, Raw.logger t a b k ∧
      j = (Spiral.testSize N i).ticks + p.ticks + 1 + k
  else fun _ _ _ => False

def level (x : Hardware) (v : x.Valid) (h : Geometry m i N u data) (r : Smaller K N)
    (det : ∀ i, Task.Deterministic (descend x v r i)) : Equipment m i K :=
  directEquipment x v h ⟨descend x v r,det⟩

variable {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid} (x : Settings ω p v)

theorem descend_det (N i : ℕ) :
    Task.Deterministic
      (descend (x.val.fill ω p v) x.property (smaller (compiled x) K N) i) :=
  Global.Concrete.deterministic x.property
    (N:=N) (fun n _ => Global.Concrete.build x.property K n) i

/-- Recursion on the actual compiled implementation. The only information
the equation supplies to `level` about smaller instances is their procedures
and a proof of determinism. Neither an answer nor a price oracle occurs. -/
theorem unroll (h : Geometry m i N u data) :
    (compiled x).equipment K m i N u data h =
      level (x.val.fill ω p v) x.property h (smaller (compiled x) K N) (descend_det x N) := by
  change (Global.Concrete.build x.property K N m i u data h).1 = _
  rw [Global.Concrete.build,Nat.strongRecOn_eq]
  rfl

end
end FastLDMI.Audit.ChoiceErase
