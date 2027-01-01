import FastLDMI.Global.Logger.End

/-! # The first and subsequent calls, including recording and pointer operations -/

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


/-- The first result is paired with an empty list. The continuation
reads the two arguments, decodes the previous bundle, extracts the old
slot, runs the additional paid traversal and constructs a list cell. -/
def firstClock (n : ℕ) := n + (Clock.fields 2 3 0).basic

/-- Load both fields of the input, both of the old bundle and its
answer, and read its slot. Write both arguments of the digit call and
the three references for its result, the gauge and the list. Finally
build a list cell and a pair of references. -/
def nextClock (n a : ℕ) :=
  n + (Clock.fields 7 5 0).basic + a + (Clock.fields 2 3 0).basic + (Clock.fields 2 2 0).basic

def routines (p : Bank (rows i) i K) : Routines (First.M i K) (Bundle i K) i where
  first j s t := ∃ k, (codes p).first j s.1 k ∧ s.2 = [] ∧ t = firstClock k
  next j s t :=
    let w := dump p j.2.1.2.raw
    ∃ k, (codes p).next (j.1,j.2.1) s.1 k ∧ s.2 = w.val :: j.2.2 ∧ t = nextClock k w.time

def per (p : Bank (rows i) i K) (v : Vouchers) (k : Prices) (f : ℕ) :=
  nextClock (fixed p v k f) (addition p.n)

theorem deterministic (w : Covered p v k) : (routines p).Deterministic := by
  have d := ((board w).det.functional (board w).engine (room i)).deterministic
  constructor
  · rintro j ⟨x,l⟩ ⟨y,t⟩ _ _ ⟨_,a,rfl,rfl⟩ ⟨_,b,rfl,rfl⟩
    obtain ⟨e,rfl⟩ := d.1 a b
    exact ⟨Prod.ext e rfl,rfl⟩
  rintro j ⟨x,l⟩ ⟨y,t⟩ _ _ ⟨_,a,rfl,rfl⟩ ⟨_,b,rfl,rfl⟩
  obtain ⟨e,rfl⟩ := d.2 a b
  exact ⟨Prod.ext e rfl,rfl⟩

end
end FastLDMI.Global.Logger
