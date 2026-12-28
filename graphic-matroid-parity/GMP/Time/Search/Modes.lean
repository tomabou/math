import GMP.Time.Search.Assemble
import GMP.Time.Search.Patch

/-!
# Scalar parameters of one physical HI mutation

A plan comprises the old round number, the mate or joint name if
needed, a path command template, and the four-site numerical edit.
Identifier zero in the tip field indicates that no pivot is performed.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Plan := (ℕ × ℕ × ℕ) × Routes.Plan × Probe.Plan
abbrev Call := (ℕ × ℕ × ℕ) × ℕ × ℕ

namespace Call
abbrev base (z : Call) := z.1.1
abbrev used (z : Call) := z.1.2.1
abbrev round (z : Call) := z.1.2.2
abbrev x (z : Call) := z.2.1
abbrev y (z : Call) := z.2.2
end Call

namespace Plan
abbrev round (d : Plan) := d.1.1
abbrev peer (d : Plan) := d.1.2.1
abbrev joint (d : Plan) := d.1.2.2
abbrev route (d : Plan) := d.2.1
abbrev pivot (d : Plan) := d.2.2
abbrev lower (d : Plan) := d.route.grow
abbrev x (d : Plan) := d.route.first
abbrev y (d : Plan) := d.route.second
abbrev tip (d : Plan) := d.route.tip
abbrev anchor (d : Plan) := d.route.anchor
abbrev bud (d : Plan) := d.pivot.bud
abbrev g (d : Plan) := d.pivot.g
abbrev b (d : Plan) := d.pivot.b

def lowerArgs (d : Plan) : Roll.Lower.Params := (d.round,d.y,d.peer,d.tip)
def upperArgs (d : Plan) : Roll.Upper.Params := (d.round,d.g,d.tip,d.anchor)

end Plan

def none : Probe.Plan := (0,0,0,0,0,false)

def reserve (w : ℕ × ℕ × ℕ) : Run (ℕ × ℕ) :=
  Cost.bind (Cost.mul 2 w.2.1) fun a =>
  Cost.bind (Cost.add w.1 a) fun b =>
  Cost.bind (Cost.add b 1) fun first =>
  Cost.bind (Cost.add first 1) fun second =>
  Cost.bind (Cost.mod w.2.2 2) fun bit =>
  branch (Cost.eq bit 0) (fun _ => ret (first,second)) (fun _ => ret (second,first))

theorem reserve_checked : Expr Bit reserve := by certify_cost

theorem reserve_cost (w : ℕ × ℕ × ℕ) : (reserve w).2 = 12 := by
  by_cases e : w.2.2 % 2 = 0 <;>
    simp [reserve,Cost.bind,branch,Cost.mul,Cost.add,Cost.mod,Cost.eq,ret,e]

variable {n m k : ℕ} {x y g z : Node n m} {t : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {f : Fork (Node n m)}

def call (t : State (Node n m) Bit) (k : ℕ) (x y : Node n m) : Call :=
  ((2*m+n,t.used,k),num x,num y)

theorem reserve_val (ok : (config A s).ChartSource t)
    (a : Node n m) (h : ℕ) (side : (config A s).base a = true ↔ h%2 = 0)
    (u : Node n m) (inside : Node n m → Bool) :
    let d := (config A s).make t a u inside
    (reserve (2*m+n,t.used,h)).1 = (num d.bud,num d.tip) := by
  intro d
  have cap : t.used ≤ 2*m+n := by
    have lim := ok.2.1.credit.limit
    have size : (config A s).input.length = 2*m := Reverse.input_size
    rw [size] at lim
    omega
  simp only [d,Config.make,Names.reserve_num A s _ _ cap]
  cases eq : (config A s).base a
  · have ne : ¬ h%2 = 0 := mt side.mpr (by simp [eq])
    simp [reserve,Cost.bind,branch,Cost.mul,Cost.add,Cost.mod,Cost.eq,ret,ne,aux,Nat.add_assoc]
  · simp [reserve,Cost.bind,branch,Cost.mul,Cost.add,Cost.mod,Cost.eq,ret,side.mp eq,aux,Nat.add_assoc]

def lower (w : Call × ℕ × Bool) : Run Plan :=
  let z := w.1
  let v := w.2.1
  branch (ret w.2.2)
    (fun _ => Cost.bind (reserve (z.base,z.used,z.round)) fun pair =>
      ret ((z.round,v,0),(true,z.x,z.y,pair.2,z.x),(pair.1,pair.2,z.y,v,z.x,true)))
    (fun _ => ret ((z.round,v,0),(true,z.x,z.y,0,z.x),none))

theorem lower_checked : Expr Bit lower := by
  unfold lower none
  certify_cost [reserve_checked]

theorem lower_cost (z : Call) (v : ℕ) (both : Bool) : (lower (z,v,both)).2 ≤ 14 := by
  cases both <;> simp [lower,Cost.bind,branch,ret,reserve_cost]

def lowerPlan (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (t : State (Node n m) Bit)
    (k : ℕ) (x y : Node n m) (both : Bool) : Plan :=
  let c := config A s
  let v := c.mate y
  let d := c.make t x y (c.pair y)
  ((k,num v,0),Routes.growPlan A s t x y both,if both then Probe.plan d v else none)

theorem lower_val (ok : (config A s).ChartSource t)
    (h : Physical.Discovery (config A s) t k x y) (both : Bool) :
    (lower (call t k x y,num ((config A s).mate y),both)).1 = lowerPlan A s t k x y both := by
  obtain ⟨i,slot⟩ := h.slot
  have side := ok.1.1.good.side k x (VL.member slot)
  let c := config A s
  let d := c.make t x y (c.pair y)
  have inside : d.inside (c.mate y) = true := by simp [d,Config.make,Config.pair]
  cases both
  · rfl
  simp only [lower,call,Call.base,Call.used,Call.round,Call.x,Call.y,branch,ret,ite_true,
    Cost.bind,reserve_val ok x k side y (c.pair y),lowerPlan,Routes.growPlan,Probe.plan]
  rw [show (c.make t x y (c.pair y)).inside (c.mate y) = true from inside]
  rfl

end GMP.Search.Change
