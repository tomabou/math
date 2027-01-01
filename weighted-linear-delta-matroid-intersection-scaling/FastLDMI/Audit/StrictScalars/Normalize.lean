import FastLDMI.Audit.StrictScalars.Primitive
import FastLDMI.Window.Crown.Decide
import FastLDMI.Execution.Candidates.Normalize

/-! # Two row normalizers

The reciprocal times an entry is implemented by a single guarded
quotient. In the six-step cell the two loads are the two indexed reads.
No nonzero condition is imposed on the input row. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3200
set_option maxHeartbeats 350000

namespace FastLDMI.Audit.StrictScalars.Normal
open LDMI Candidates MM.Schur
open MM (Result tabulate Bound)
open Gliding.Columns (divide divide_eq)
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K] {z : K → Bool} {n : ℕ}

theorem fraction (h : ZeroOracle z) (x y : K) :
    divide z x y = ⟨y⁻¹*x,6⟩ := by
  rw [divide_eq h,div_eq_mul_inv,mul_comm]

inductive Step (V : Type) where
  | load | indexEq | price (i : V) | twice | add | le | either | zero | select | save | ret

def primary (z : K → Bool) (q : V → ℤ) (f : V → K) (a : V) (u : ℤ) (i : V) : Result K :=
  let take := decide (i = a) || decide (q i ≤ q a + 2*u)
  let b := divide z (f i) (f a)
  let ops : List (Step V) := [.load,.load,.indexEq,.load,.price i,.load,.price a,
    .load,.twice,.add,.le,.either,.load,.zero,.select,.save,.ret]
  ⟨if take then b.value else 0,ops.length + b.cost⟩

def row (z : K → Bool) (v : Axis V) (q : V → ℤ) (f : V → K) (a : V) (u : ℤ) :=
  (DTree.Index.ofAxis v).fill (0 : K) (primary z q f a u)

theorem row_eq (h : ZeroOracle z) (v : Axis V) (q : V → ℤ) (f : V → K) (a : V) (u : ℤ) :
    row z v q f a u = Gliding.Crown.normalize v q f a u := by
  unfold row Gliding.Crown.normalize
  congr 1
  funext i
  simp only [primary,Bool.or_eq_true,decide_eq_true_eq,fraction h]
  rfl

def adaptive (z : K → Bool) (cut : Bool) (pos : 0 < n) (x : Fin n → K)
    (q : Fin n → ℤ) (b : Flags n) (l : ℤ) :
    Result (Adapt.Stage K n × (Fin n → ℤ)) :=
  let h := (scan z pos q x).result
  let t := tabulate (Bound.given n) (fun j => eval (clip cut q h.value l x j))
  let v := tabulate (Bound.given n) (fun j => divide z (t.value j) (t.value h.value))
  let r := tabulate (Bound.given n) (fun j => eval (delta v.value h.value j))
  let u := members b
  let a := Adapt.Stage.mk h.value t.value v.value r.value q l b u.value
  let c := tabulate (Bound.given n) (fun j => eval (update a q j))
  ⟨(a,c.value),1+1+h.cost+1+t.cost+1+v.cost+1+r.cost+1+u.cost+1+8+1+c.cost+2⟩


variable [DecidableEq K]

theorem adaptive_eq (h : ZeroOracle z) (cut : Bool) (pos : 0 < n) (x : Fin n → K)
    (q : Fin n → ℤ) (b : Flags n) (l : ℤ) :
    adaptive z cut pos x q b l = Adapt.normalize cut pos x q b l := by
  rw [← Candidates.normalize_eq h]
  simp only [adaptive,Candidates.normalize,ratio_exact,fraction h]

end
end FastLDMI.Audit.StrictScalars.Normal
