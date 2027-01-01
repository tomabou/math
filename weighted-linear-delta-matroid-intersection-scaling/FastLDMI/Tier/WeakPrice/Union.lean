import FastLDMI.Tier.WeakPrice.Call

/-! # Computing the inter-label update without assembling a dense product -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}


open Pulse

def eqTag (v : Axis V) (g : V → V) (i j : V) := do
  let a ← Pulse.read g i
  let b ← Pulse.read g j
  equal v a b

theorem eqTag_val (v : Axis V) (g : V → V) (i j : V) :
    (eqTag v g i j).val = decide (g i = g j) := rfl

theorem eqTag_time (v : Axis V) (g : V → V) (i j : V) :
    (eqTag v g i j).time = 11 := rfl

def gate (v : Axis V) (g : V → V) (i j : V) (z : K) := do
  let t ← eqTag v g i j
  test t (fun _ => ref z) (fun _ => ref (0:K))

theorem gate_val (v : Axis V) (g : V → V) (i j : V) (z : K) :
    (gate v g i j z).val = if g i = g j then z else 0 := by
  simp [gate,test,eqTag_val,apply_ite Pulse.val]

theorem gate_time (v : Axis V) (g : V → V) (i j : V) (z : K) :
    (gate v g i j z).time = 15 := by
  simp only [gate,bind_time,eqTag_time,test]
  split <;> rfl

def combineCell (v : Axis V) (g k : V → V) (X A : Matrix V V K) (i j : V) := do
  let x ← Pulse.cell X i j
  let y ← Pulse.cell A i j
  let a ← gate v g i j x
  let b ← gate v k i j x
  let u ← fsub b a
  fadd u y

theorem combine_time (v : Axis V) (g k : V → V) (X A : Matrix V V K) (i j : V) :
    (combineCell v g k X A i j).time ≤ 55 := by
  simp only [combineCell,bind_time,cell_time,gate_time,fsub,fadd]
  exact le_rfl

def combine (v : Axis V) (g k : V → V) (w : Tiny.Work V K) := do
  let x ← ref w.output
  let X ← ref w.links
  let a ← ref x.B
  let Y ← Pulse.fill v v (combineCell v g k X a)
  let z ← ref (Tiny.setB x Y)
  let e ← ref w.extra
  ref (Tiny.Work.mk z X e)

def union (g k : V → V) (w : Tiny.Work V K) := {w with output := WeakPrice.join w.output g k w.links}

theorem combine_val (v : Axis V) (g k : V → V) (w : Tiny.Work V K) :
    (combine v g k w).val = union g k w := by
  have e : (Pulse.fill v v (combineCell v g k w.links w.output.B)).val =
      Sectional.enter g k w.links + w.output.B := by
    ext i j
    simp only [fill_val,combineCell,bind_val,cell_val,gate_val,Sectional.enter,
      Sectional.diagonal,Matrix.add_apply,Matrix.sub_apply,of_apply,fsub,fadd]
  simp only [combine,bind_val,ref_val,e]
  rfl

theorem combine_time_total (v : Axis V) (g k : V → V) (w : Tiny.Work V K) (h : v.len ≤ n) :
    (combine v g k w).time ≤ 80*(n+1)^2 := by
  have t := fill_time v v (combine_time v g k w.links w.output.B)
  simp only [combine,bind_time,ref_time,ref_val]
  linarith [Nat.mul_le_mul h h,Nat.zero_le (n*n)]

end
end FastLDMI.Tier.WeakPrice
