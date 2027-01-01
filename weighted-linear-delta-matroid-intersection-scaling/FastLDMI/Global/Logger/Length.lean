import FastLDMI.Global.Logger.Carry

/-! # One list cell per executed refinement -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a : ℝ} {G : MM.Kernels}


open Numeric.Entry.StorageOps

variable {x y : EntryValue i K} {z : Result i K} {s : Bundle i K} {l : List (PairTable i K)}
    {A : First.M i K} {B : ChartMat i K} {b c : Fin i → ℤ} {γ : ℕ}


open Scaling.Driver

abbrev Step (i : ℕ) (K : Type) := Scaling.Driver.Stage (First.M i K) (Bundle i K) i

theorem startLength {S : Step i K} {n} {j} (b : Scaling.Driver.boot (routines p) j S n) :
    S.2.2.length = 0 := by
  obtain ⟨y,t,⟨z,a,b,_,⟨_,_,g,_⟩,_⟩,rfl,_⟩ := b
  change y.2.length = 0
  rw [g]; rfl

theorem nextLength {S T : Step i K} {n} (a : advance (routines p) S T n) :
    T.2.2.length = S.2.2.length+1 ∧ T.1.2.1 = S.1.2.1 / 2 := by
  obtain ⟨v,_,_,⟨z,_,_,⟨rfl,_⟩,⟨y,_,⟨_,_,_,⟨rfl,_⟩,⟨_,_,g,_⟩,_⟩,rfl,_⟩,_⟩,⟨rfl,_⟩,_⟩ := a
  exact ⟨(congrArg List.length g).trans (List.length_cons ..),rfl⟩

theorem length {S T : Step i K} {n} (a : digitLoop (routines p) S T n) (k : ℕ)
    (u : S.1.2.1 = Scaling.Driver.power k) :
    T.2.2.length ≤ S.2.2.length+k := by
  unfold digitLoop at a
  induction a generalizing k with
  | stop => exact Nat.le_add_right ..
  | @step s y t _ _ e a _ ih =>
    obtain ⟨p,n⟩ := nextLength a
    cases k with
    | zero => simp [refining,u] at e
    | succ k =>
      have q := ih k (by rw [n,u,power_half])
      omega

end
end FastLDMI.Global.Logger
