import FastLDMI.Audit.CallTree.Services
import FastLDMI.Global.Spiral.Prepend
import FastLDMI.Window.Convoy.Program

/-! # Positive time at the physical service interfaces

The claims apply to every terminating execution, even when its input
does not satisfy a correctness invariant. In particular, no lower bound
is inferred from a tariff or an asymptotic estimate.
-/

open LDMI
namespace FastLDMI.ServiceTime
open Global Scaling
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000

variable {A B C T I W K : Type} {m i N u : ℕ}

def Positive (op : Task A B) := ∀ ⦃x y t⦄, op x y t → 0 < t

theorem bind_pos (p : Pulse A) (f : A → Pulse B) : 0 < (p >>= f).time := by
  rw [Pulse.bind_time]
  exact Nat.add_pos_left (Nat.succ_pos _) _

theorem start (p : Pulse A) (f : A → Task B C) : Positive (Spiral.start p f) := by
  rintro _ _ _ ⟨_,_,rfl⟩
  exact Nat.add_pos_left (Nat.succ_pos _) _

theorem invoked (f : A → MM.Result B) :
    Positive (Gliding.Stations.task fun x => Pulse.invoke (f x)) := by
  rintro _ _ _ ⟨_,rfl⟩
  exact Nat.add_pos_left (Nat.succ_pos _) _

theorem margin (f : Numeric.Dynamic.Margin.Tasks A B C) (d r : ℕ) :
    Positive (Numeric.Dynamic.Margin.prepare f d r) := by
  rintro _ _ _ ⟨_,_,_,_,_,_,rfl⟩
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_right _ (by decide : 0 < 3)) _) _

structure Upper (f : Rack T I K) : Prop where
  rebuild : Positive f.rebuild
  watch : ∀ w, Positive (f.watch w)
  batch : ∀ w, Positive (f.batch w)

theorem staged (p : Pulse A) (f : A → Rack T I K) : Upper (Spiral.staged p f) :=
  ⟨start p (fun a => (f a).rebuild),fun w => start p (fun a => (f a).watch w),
    fun w => start p (fun a => (f a).batch w)⟩

structure Moves (f : Global.Motion T I K W) : Prop where
  sizes : Positive f.sizes
  trial : ∀ z, Positive (f.trial z)
  individual : Positive f.individual
  low : ∀ z, Positive (f.low z)
  high : Positive f.high
  advance : Positive f.advance

variable [Field K] [DecidableEq K] {data : Label m i}

theorem convoy (g : MM.Kernels) (h : Geometry m i N u data) :
    Moves ((Gliding.Convoy.program g K m i N u data h).complete (unitMotion g h)) := by
  let w := Tier.Emit.ordinal m
  let t := Tier.Emit.ordinal (Numeric.Entry.Code.width m i)
  let v := Global.both m i
  let seed := Global.terminal h.vertex_pos i
  constructor
  · rintro _ _ _ ⟨_,rfl⟩
    exact bind_pos _ _
  · exact fun _ => invoked (Gliding.Ruler.quoteAll w (Tier.Emit.ordinal i) t v g.menu)
  · exact invoked (Gliding.Ship.quote w v g.menu)
  · exact fun _ => invoked (Gliding.Ruler.raiseAll w t v seed g.menu)
  · intro x y k p
    exact p.2.symm ▸ (show 0 < (Sprint.execute t w v seed g.menu x).time from bind_pos _ _)
  · exact invoked (Gliding.Convoy.perform w v seed g.menu)

structure Ready (q : Bank m i K) : Prop where
  upper : Upper q.high
  moves : Moves q.motion

theorem Ready.positive {q : Bank m i K} (h : Ready q) {op : Task A B}
    (w : CallTree.Service q op) : Positive op := by
  cases w with
  | harvest =>
    rintro _ _ _ ⟨_,rfl⟩
    exact bind_pos _ _
  | rebuild => exact h.upper.rebuild
  | watch w => exact h.upper.watch w
  | batch w => exact h.upper.batch w
  | prepare w => exact margin (Tier.Tail.tasks q.cfg q.pricer w) q.base q.power
  | sizes => exact h.moves.sizes
  | trial z => exact h.moves.trial z
  | individual => exact h.moves.individual
  | advance => exact h.moves.advance
  | high => exact h.moves.high
  | low z => exact h.moves.low z

end FastLDMI.ServiceTime
