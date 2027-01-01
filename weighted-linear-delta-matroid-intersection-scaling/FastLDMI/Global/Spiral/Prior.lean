import FastLDMI.Global.Spiral.Invocation
import FastLDMI.Global.Finder.RequestCode

/-! # The recursive call environment contains the actual smaller procedures -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}


/-- An implementation indexed by public dimensions. The proof is used
only to justify that the scheduled calls terminate. -/
abbrev AtSize (f : ScaleFees) (K : Type) [Field K] [DecidableEq K] (n : ℕ) :=
  ∀ (m i u : ℕ) (data : Label m i), Geometry m i n u data →
    { e : Equipment m i K // Installed e f data n u }

abbrev Prior (f : ScaleFees) (K : Type) [Field K] [DecidableEq K] (N : ℕ) :=
  ∀ n, n < N → AtSize f K n

variable (q : Arithmetic ε) (d : 0 < D) (r : Prior f K N)

def smaller (i : ℕ) (z : size i < N) :=
  r (size i) z _ _ _ _ (geometry i d)

def recurse (i : ℕ) (z : size i < N) :=
  subcall q D (geometry i d) (smaller d r i z).1

theorem form (i : ℕ) (z : size i < N) :
    let p := (prepare D i).out
    let h := geometry i d
    let e := (smaller d r i z).1
    ∃ j, TS2.Recursive.Logging (recurse q d r i z p) N (pitch N)
      (Logger.chargeFor (q.driver h D e)
        (q.vouchers f (size i) p.1) (q.prices f D (size i) j) (slack D (size i)) N) := by
  obtain ⟨v,w⟩ := Arithmetic.control (positive i) d
  exact subcall_ok q d (geometry i d) (smaller d r i z).2 v w z.le

/-- The domain check is a single scalar comparison after computing
the public array lengths. Out-of-domain branches cannot occur in a
certified invocation. -/
def testSize (N i : ℕ) : Value Bool :=
  let p := Dispatch.eval layout i
  let b := Pulse.lt p.out.2 N
  ⟨b.val,p.ticks+2+b.time+1⟩

def invoke (i : ℕ) : TS2.Recursive.Logger i K :=
  if z : (testSize N i).out = true then
    let m := recurse q d r i (of_decide_eq_true z) (prepare D i).out
    fun x y t => ∃ l, m x y l ∧ t = (testSize N i).ticks + (prepare D i).ticks + 1 + l
  else fun _ _ _ => False

theorem deterministic (i : ℕ) : (invoke q d r i).Deterministic := by
  unfold invoke
  split
  next m =>
    obtain ⟨_,a⟩ := form q d r i (of_decide_eq_true m)
    rintro x y z t w ⟨j,h,rfl⟩ ⟨k,p,rfl⟩
    obtain ⟨rfl,rfl⟩ := a.det h p
    exact ⟨rfl,rfl⟩
  exact fun e => e.elim

def source : Finder.Tied.Source K := ⟨invoke q d r,deterministic q d r⟩

end
end FastLDMI.Global.Spiral
