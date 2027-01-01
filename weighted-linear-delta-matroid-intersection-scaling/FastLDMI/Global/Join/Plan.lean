import FastLDMI.Global.Join.Assemble

/-! # Paying for the initial parameters -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

open Numeric.Machine Reduction.Physical

abbrev Dimensions := ℕ × ℕ × ℕ

def dimensions (v : Dimensions) :=
  let i := labels v.1 v.2.1 v.2.2
  (i,rows i,size i)

def sizing : Prog dimensions :=
  let n := Prog.left (A:=ℕ) (B:=ℕ×ℕ)
  let x := Prog.right (A:=ℕ) (B:=ℕ×ℕ) |>.fst
  let y := Prog.right (A:=ℕ) (B:=ℕ×ℕ) |>.snd
  let i := ((Prog.times (Prog.low 52) n).plus (Prog.times (Prog.low 50)
    ((x.plus (Prog.low 1)).plus (y.plus (Prog.low 1))))).plus (Prog.low 5)
  let m := ((Prog.low 2).times i).plus (Prog.low 2)
  let N := (Prog.low 64).times (((Prog.low 4).times i).plus (Prog.low 1))
  i.pair (m.pair N)

theorem sizing_small : sizing.bound ≤ 500 := by decide

/-- Compute both the public dimensions and the settings from the same
public input. The first and second calls are linked by a projection of
the returned array sizes. -/
def prepareDims (D n x y : ℕ) : Value Margin.Settings :=
  let d := Dispatch.eval sizing (n,x,y)
  let N := d.out.2.2
  let a := Dispatch.eval (Margin.setup N D 300) N
  ⟨a.out,d.ticks + 2 + a.ticks + 1⟩

theorem prepareDims_chosen (d : 0 < D) (n x y : ℕ) :
    Margin.Chosen (size (labels n x y)) D 300 (prepareDims D n x y).out :=
  chosen (positive _) d

def overhead (D : ℕ) := 20000000000*(D+301)

theorem prepareDims_le (d : 0 < D) (n x y : ℕ) :
    (prepareDims D n x y).ticks + 1 ≤ overhead D*inputSize n x y := by
  let N := size (labels n x y)
  have a := (sizing.time_le (n,x,y)).trans sizing_small
  have b : N ≤ 64*(421*inputSize n x y) := Nat.mul_le_mul_left _ (dim_bound ..)
  have j : 0 < inputSize n x y := by unfold inputSize; omega
  have c := (Margin.setup_run (positive (labels n x y)) d (by decide : 2 ≤ 300)).2
  change (Margin.setup N D 300).time N ≤ 1000*(1+D+300)*(N+1) at c
  change sizing.time (n,x,y)+2+(Margin.setup N D 300).time N+1+1 ≤ _
  have z := Nat.mul_le_mul_left (1000*(1+D+300)) (show N+1 ≤ 30000*inputSize n x y by omega)
  unfold overhead
  nlinarith [c.trans z]


end
end FastLDMI.Global
