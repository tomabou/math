import FastLDMI.Execution.Subcall.Moves

/-! # One dispatch and the full cost of each movement operator -/

open Matrix LDMI LDMI.Check
namespace FastLDMI
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
open Subcalls
noncomputable section
namespace Pairing

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3800
set_option maxHeartbeats 290000

variable {K A B : Type} {i m n N u : ℕ}
variable [Field K] [DecidableEq K] {data : Label m i}

def Invocation (c : Code A B) (f : A → MM.Result B) : Prop :=
  ∀ x y l, c.run x y l ↔
    y = (f x).value ∧ l = eval (Pulse.invoke (f x)) ∧ Subcalls.elapsed l = 1+(f x).cost

theorem paid (f : A → MM.Result B) :
    Invocation (.expr fun x => Pulse.invoke (f x)) f := by
  intro x y l
  change direct _ _ _ _ ↔ _
  simp only [direct,Pulse.invoke_val]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,count_eval _⟩
  · exact fun a => ⟨a.1,a.2.1⟩

theorem convoy (g : MM.Kernels) (h : Geometry m i N u data) :
    let c := Subcalls.convoy (K:=K) g h
    let w := Tier.Emit.ordinal m
    let k := Tier.Emit.ordinal i
    let t := Tier.Emit.ordinal (Numeric.Entry.Code.width m i)
    let v := Global.both m i
    let seed := Global.terminal h.vertex_pos i
    (∀ z, Invocation (c.trial z).code (Gliding.Ruler.quoteAll w k t v g.menu)) ∧
    Invocation c.individual.code (Gliding.Ship.quote w v g.menu) ∧
    (∀ z, Invocation (c.low z).code (Gliding.Ruler.raiseAll w t v seed g.menu)) ∧
    Invocation c.advance.code (Gliding.Convoy.perform w v seed g.menu) := by
  exact ⟨fun _ => paid _,paid _,fun _ => paid _,paid _⟩

end Pairing
end
end FastLDMI
