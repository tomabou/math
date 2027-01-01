import FastLDMI.Global.Spiral.Lengths

/-! # Initializing the scalar controls for each request -/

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


/-- The scalar controls consist of the branch bit, its padded search
dimension, the depth ceiling, the number of log levels, the local
solver depth, the fan multiplier, the extra slot count and both
scales of the rectangular subroutine. -/
abbrev Public := Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def preset (B N m i M : ℕ) : Pulse Public := do
  let v ← axesLength m i
  let b ← Depot.log N
  let k ← Pulse.plus b 2
  let g ← execute formula k
  let n ← columns v g
  let c ← depth b
  let a ← expand b c g
  let x ← multiply a M
  let t ← above B N
  let y ← width t N
  let p₁ ← Pulse.join a x
  let p₂ ← Pulse.join n p₁
  let p₃ ← Pulse.join g p₂
  let p₄ ← Pulse.join k p₃
  let p₅ ← Pulse.join b p₄
  let p₆ ← Pulse.join c p₅
  let p₇ ← Pulse.join y p₆
  Pulse.join t p₇

def shape (B N m i M : ℕ) : Public :=
  let t := decide (B<N)
  (t,Platter.pad t N*N,largeLimit N,bits N,bits N+2,fan N,Cache.SizePlan.room m i N,pad N,pad N*M)

theorem follow {X Y : Type} {p : Pulse X} {f : X → Pulse Y} {x : X} {y : Y}
    (a : p.val = x) (b : (f x).val = y) : (p >>= f).val = y := by subst x;exact b

theorem preset_val (B N m i M : ℕ) :
    (preset B N m i M).val = shape B N m i M := by
  unfold preset
  refine follow (axes_val m i) ?_
  refine follow (show (Depot.log N).val = bits N from Depot.log_val _) ?_
  refine follow (x:=bits N+2) rfl ?_
  refine follow (show (execute formula (bits N+2)).val = Cache.SizePlan.fan N from
    (executed ..).1) ?_
  refine follow (columns_val ..) ?_
  refine follow (show (depth (bits N)).val = largeLimit N from depth_val _) ?_
  refine follow (show (expand (bits N) (largeLimit N) (Cache.SizePlan.fan N)).val = pad N from
    expand_val ..) ?_
  refine follow (multiply_val ..) ?_
  refine follow (above_val ..) ?_
  refine follow (width_val ..) ?_
  simp only [Pulse.bind_val,Pulse.join,shape,Cache.SizePlan.room]

theorem preset_time (B : ℕ) (h : Geometry m i N u data) :
    (preset B N m i data.M).time + 1 ≤ 2000*N := by
  have b := (formula.time_le ((Depot.log N).val+2)).trans formula_small
  have t := Depot.log_le N
  have p := h.pos
  simp only [preset,Pulse.bind_time,axes_time,Pulse.join,(executed ..).2,depth_time,
    multiply_time,Pulse.plus]
  have c := columns_time (axesLength m i).val (execute formula ((Depot.log N).val+2)).val
  have d := expand_time (Depot.log N).val (depth (Depot.log N).val).val
    (execute formula ((Depot.log N).val+2)).val
  have v := above_time B N
  have w := width_time (above B N).val N
  have n := (axes_val m i).trans_le ((Nat.le_succ _).trans (in_limit h))
  omega

end
end FastLDMI.Global.Spiral
