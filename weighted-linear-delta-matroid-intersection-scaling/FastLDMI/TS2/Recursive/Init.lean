import FastLDMI.TS2.Recursive.Switch
import FastLDMI.TS2.Recursive.Paint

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

def tagged (B : PairTable i K) (x y : Labels i ⊕ Labels i) :=
  Pulse.view x
    (fun p => Pulse.view y (fun q => cell B p q) fun q => do
      let b ← equal (pairs i) p q
      test b (fun _ => ref (1:K)) (fun _ => ref 0))
    (fun p => Pulse.view y (fun q => do
      let b ← equal (pairs i) p q
      test b (fun _ => fneg (1:K)) (fun _ => ref 0)) (fun _ => ref 0))

theorem tagged_val (B : PairTable i K) (x y : Labels i ⊕ Labels i) :
    (tagged B x y).val = Reduction.Padding.attach B x y := by
  rcases x with _|_ <;> rcases y with _|_ <;>
    simp [tagged,Pulse.view,Reduction.Padding.attach,equal,test_val,fneg]

theorem tagged_time (B : PairTable i K) (x y : Labels i ⊕ Labels i) :
    (tagged B x y).time ≤ 16 := by
  rcases x with _|_ <;> rcases y with _|_ <;>
    simp [tagged,Pulse.view,equal,test_time,fneg] <;> split <;> decide

def launch (B : PairTable i K) (x y : Header i) := do
  let u ← split x
  let v ← split y
  tagged B u v

theorem launch_time (B : PairTable i K) (x y : Header i) :
    (launch B x y).time ≤ 54 := by
  simp only [launch,bind_time]
  have := tagged_time B (split x).val (split y).val
  have := split_time x
  have := split_time y
  omega

def indexing (i : ℕ) : Axis (Header i) := .sum (ord (2*i)) (pairs i)
theorem indexing_len (i : ℕ) : (indexing i).len = 4*i := by
  simp [indexing,pairs,ord,Axis.len,Axis.indices];omega

def init (B : PairTable i K) := fill (indexing i) (indexing i) (launch B)

theorem init_val (B : PairTable i K) : (init B).val = seed B := by
  ext x y
  simp [init,fill_val,launch,split_val,tagged_val,seed]

theorem init_time (B : PairTable i K) : (init B).time ≤ 1000*(i+1)^2 := by
  apply (fill_time _ _ (launch_time B)).trans
  rw [indexing_len]
  nlinarith

end Recursive

end
end FastLDMI.TS2
