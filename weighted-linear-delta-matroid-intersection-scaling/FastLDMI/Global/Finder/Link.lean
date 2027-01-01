import FastLDMI.Global.Finder.Lookup

/-! # Metered installation of all artificial links and extraction of end labels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]

namespace EmitWire
open Pulse
variable (tt : Axis T) (vv : Axis V) (u : Slots V) (i : V) 
    (ll : Axis (Axes T I)) (o : Slots (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K)
    (a b : Axes T (Axes T I))

def guide := do
  let z ← tab vv (level u)
  join u.hub z

theorem guide_val : (guide vv u).val = (u.hub,u.track.level) := by
  simp only [guide,bind_val,tab_val,level_val,Pulse.join]

theorem guide_time : (guide vv u).time ≤ 9+vv.len*24 := by
  simp only [guide,bind_time,Pulse.join]
  have := tab_le vv (level_time u)
  omega

def grid := fill (Emit.axis tt ll) (Emit.axis tt ll) (probe ll o B)

theorem grid_val : (grid tt ll o B).val = Matrix.of (o.expose B) := by
  ext i j
  exact probe_val ..

theorem grid_time : (grid tt ll o B).time ≤ 6+(tt.len+2*ll.len)*(8+(tt.len+2*ll.len)*124) := by
  have e := fill_time (Emit.axis tt ll) (Emit.axis tt ll) (probe_time ll o B)
  have z : (Emit.axis tt ll).len = tt.len + 2*ll.len := by
    simp [Emit.axis,Axis.len,Axis.indices,two_mul]
  rw [z] at e; exact e

variable [DecidableEq K]

def install := do
  let z ← guide ll o
  let g ← grid tt ll o B
  let a ← join z g
  Pulse.eval (Emit.write tt ll ll K) a

theorem install_val : (install tt ll o B).val = rearrange o B := by
  simp only [install,bind_val,guide_val,grid_val]
  rfl

theorem install_time : (install tt ll o B).time ≤ 2500*(tt.len+2*ll.len+1)^2 := by
  simp only [install,bind_time]
  have f := guide_time ll o
  have g := grid_time tt ll o B
  have h := eval_le (Emit.write tt ll ll K)
    (Pulse.join (guide ll o).val (grid tt ll o B).val).val
  simp only [Pulse.join] at h ⊢
  ring_nf at f g h ⊢
  omega

variable (K : Type) [Field K] [DecidableEq K] (d : Finset V)

def tips := do
  let z ← guide vv u
  let a ← join z d
  Pulse.eval (Emit.select K vv vv) a

theorem tips_val : (tips vv u K d).val = u.track.top d := by
  simp only [tips,bind_val,guide_val]
  rfl

theorem tips_time : (tips vv u K d).time ≤ 500*(vv.len+1)^2 := by
  simp only [tips,bind_time]
  have f := guide_time vv u
  have h := eval_le (Emit.select K vv vv) (Pulse.join (guide vv u).val d).val
  simp only [Pulse.join] at h ⊢
  ring_nf at h ⊢
  omega

end EmitWire

end
end FastLDMI.Global.Finder
