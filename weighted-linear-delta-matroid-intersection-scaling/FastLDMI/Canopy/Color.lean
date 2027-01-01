import FastLDMI.Canopy.Vertex
import FastLDMI.Pulse.Sum

/-! # Side bits and depth parity of every output vertex -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable (z : Axis W) (g : Diagram W k)

def lower (a : Fin k) (y : W) := do
  let d ← ref g.d
  let t ← ref d.decode
  let o ← read t y
  Pulse.cases o (fun _ => ref false) (fun b => do
    let f ← ref g.bit
    let r ← read f a
    read r b)

def red (y : W) := do
  let d ← ref g.d
  let t ← ref d.decode
  let o ← read t y
  Pulse.cases o (fun _ => do
    let r ← ref d.odd
    equal z y r) (fun b => do
    let f ← ref g.red
    read f b)

def side (e y : W) := do
  let d ← ref g.d
  let t ← ref d.decode
  let o ← read t e
  Pulse.cases o (fun _ => do
    let r ← ref d.odd
    let a ← equal z e r
    test a (fun _ => red z g y) (fun _ => ref false))
    (fun i => lower g i y)

theorem side_val (e y : W) : (side z g e y).val = g.bits e y := by
  simp only [side,red,lower,bind_val,Pulse.read,ref_val,equal,test_val,decide_eq_true_eq,cases_val,
    Diagram.bits,Diagram.color,Diagram.lower]
  cases g.d.decode e <;> cases g.d.decode y <;> rfl

theorem lower_le (a : Fin k) (y : W) : (lower g a y).time ≤ 20 := by
  simp only [lower,bind_time,ref_time,Pulse.read,cases_time]
  split <;> decide

theorem red_le (y : W) : (red z g y).time ≤ 16 := by
  simp only [red,bind_time,ref_time,Pulse.read,cases_time,equal]
  split <;> decide

theorem side_le (e y : W) : (side z g e y).time ≤ 35 := by
  have := red_le z g y
  simp only [side,bind_time,ref_time,Pulse.read,equal,test_time,cases_time]
  split
  · split <;> omega
  next a _ => have := lower_le g a y; omega

def sides := tab z fun e => tab z (side z g e)

theorem sides_val : (sides z g).val = g.bits := by simp only [sides,tab_val,side_val]

theorem sides_le : (sides z g).time ≤ 4+z.len*(4+z.len*39+4) :=
  tab_le z fun e => tab_le z (side_le z g e)

def shade (a : Finset W) (b : W → W → Bool) (y : W) := do
  let n ← countOn z a fun e => do
    let r ← read b e
    read r y
  Pulse.odd n

theorem shade_val (y : W) :
    (shade z g.d.edges g.bits y).val = tint g.bare y := by
  simp only [shade,bind_val,odd_val,countOn_val,Pulse.read,tint,path,Diagram.bare]

theorem shade_le (a : Finset W) (b : W → W → Bool) (y : W) :
    (shade z a b y).time ≤ 23+z.len*27 := by
  rw [shade,bind_time,odd_time]
  have w := countOn_le z a (n:=7) (f:=fun e => do let r ← read b e; read r y)
    (fun _ => le_rfl)
  omega

end FastLDMI.Harvest.Code
