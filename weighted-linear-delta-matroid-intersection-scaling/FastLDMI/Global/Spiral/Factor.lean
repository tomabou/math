import FastLDMI.Global.Spiral.Scalar

/-! # Scalar polynomial for the auxiliary array expansion -/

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

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}


open Numeric.Machine Arms

def push {g : ℕ → ℕ} (p : Prog g) (x : ℕ) (small : x ≤ 256 := by decide) :
    Prog (fun n => g n*256+x) := (p.times (Prog.low 256)).plus (Prog.low x small)

/- Horner coefficients for the fixed polynomial Falcon.rate.
They are assembled by shifts and additions of small literals. -/

def coeff0 :=
  (push (push (push (push (push (push (push (Prog.low (A:=ℕ) 217) 181) 217) 38) 61) 146) 180) 0)

def coeff1 :=
  (push (push (push (push (push (push (push (push (Prog.low (A:=ℕ) 1) 197) 198) 161) 208) 185) 13) 112) 0)

def coeff2 :=
  (push (push (push (push (push (push (push (push (Prog.low (A:=ℕ) 1) 97) 13) 9) 60) 36) 114) 240) 0)

def coeff3 :=
  (push (push (push (push (push (push (push (Prog.low (A:=ℕ) 116) 146) 203) 126) 177) 72) 0) 0)


def formula : Prog (fun n => Falcon.rate n) :=
  let x := Machine.Prog.copy (A:=ℕ)
  let a := coeff2.plus (x.times coeff3)
  let b := coeff1.plus (x.times a)
  (coeff0.plus (x.times b)).cast fun n => by
    unfold Falcon.rate Falcon.fee Falcon.budget Dale.fee Dale.rate Lagoon.rate Quay.price
      Dune.bill Dune.fee Dune.rate Quay.budget Cove.rate Brook.rate TJ.Many.Extended.cost
      TJ.BuildMany.cost TJ.Extended.cost TJ.Tree.work TJ.Tree.port TJ.Seed.budget DNS.rate
    simp only [id_eq]
    ring

theorem formula_small : formula.bound ≤ 500 := by decide

end
end FastLDMI.Global.Spiral
