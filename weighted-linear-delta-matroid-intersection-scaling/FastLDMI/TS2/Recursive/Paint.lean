import FastLDMI.TS2.Recursive.Double

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

open Pulse (cell fmul fsub fneg finv ref bind_time bind_val ref_time ref_val
  fill fill_val fill_time test test_val test_time equal)
variable [DecidableEq K] {L : List (PairTable i K)}

def ord (n : ℕ) : Axis (Fin n) := .fin n ⟨0,0,0,0⟩
def pairs (i : ℕ) : Axis (Labels i) := .sum (ord i) (ord i)

@[simp] theorem pairs_len (i : ℕ) : (pairs i).len = i+i := by
  simp [pairs,ord,Axis.len,Axis.indices]

def other (p : Labels i) : Pulse (Labels i) :=
  Pulse.view p (fun x => ref (inr x)) (fun x => ref (inl x))

@[simp] theorem other_val (p : Labels i) : (other p).val = p.swap := by cases p <;> rfl
@[simp] theorem other_time (p : Labels i) : (other p).time = 4 := by cases p <;> rfl

def entry (G B : PairTable i K) (p q : Labels i) : Pulse K := do
  let t ← other p
  let a ← cell G p p
  let b ← cell G p t
  let c ← cell G t p
  let d ← cell G t t
  let x ← cell B p q
  let z ← cell B t q
  let s ← fmul d x
  let u ← fmul c z
  let e ← fsub s u
  let v ← fmul a d
  let w ← fmul b c
  let r ← fsub v w
  let j ← finv r
  fmul e j

theorem entry_val (w : Localized G) (B : PairTable i K) (p q : Labels i) :
    (entry G B p q).val = ((G⁻¹)ᵀ * B) p q := by
  simp only [entry,bind_val,other_val,Pulse.cell_val,Pulse.finv_val,fmul,fsub,
    ← div_eq_mul_inv]
  exact formula w p q B

theorem entry_time (G B : PairTable i K) (p q : Labels i) : (entry G B p q).time ≤ 100 := by
  simp only [entry,bind_time,other_time,other_val,Pulse.cell_time,Pulse.cell_val,fmul,fsub]
  have := Pulse.finv_le (G p p * G p.swap p.swap - G p p.swap * G p.swap p)
  omega

def paint (G : PairTable i K) (r : PairTable i K × K) := do
  let Q ← Pulse.fst r
  let t ← Pulse.snd r
  let H ← fill (pairs i) (pairs i) (entry G Q)
  let u ← fneg t
  Pulse.join H u

theorem paint_val (w : Localized G) (r : PairTable i K × K) :
    (paint G r).val = ((G⁻¹)ᵀ * r.1,-r.2) := by
  simp [paint,fill_val,Pulse.fst,Pulse.snd,fneg,Pulse.join,entry_val w]
  rfl

theorem paint_time (G : PairTable i K) (r : PairTable i K × K) :
    (paint G r).time ≤ 500*(i+1)^2 := by
  have e := fill_time (pairs i) (pairs i) (entry_time G r.1)
  rw [pairs_len] at e
  let C := (fill (pairs i) (pairs i) (entry G r.1)).time
  change 2+1+(2+1+(C+1+(2+1+4))) ≤ _
  have z : ∀ k : ℕ, k ≤ 6+(i+i)*(8+(i+i)*(100+4)) →
      2+1+(2+1+(k+1+(2+1+4))) ≤ 500*(i+1)^2 := by
    intro k hk
    nlinarith only [hk,Nat.zero_le i]
  exact z C e

end Recursive

end
end FastLDMI.TS2
