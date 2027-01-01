import FastLDMI.Arms.TJ.Cull.Filter

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable {x y u v a d c z : K} {e f g : Bool}

variable [DecidableEq K] {p : Plane K}

/-- Coordinates (c,d) are the pending symbol and the symbol sent into
the first recursive call. In a temporary-column branch they are
(y,x-a*y). -/
inductive Style (K : Type)
  | pair
  | temp (a : K)

namespace Style
variable {w : Style K}

def hold (w : Style K) (x y : K) := match w with
  | .pair => x
  | .temp _ => y

def give (w : Style K) (x y : K) := match w with
  | .pair => y
  | .temp a => x-a*y

def left (w : Style K) (c d : K) := match w with
  | .pair => c
  | .temp a => d+a*c

def right (w : Style K) (c d : K) := match w with
  | .pair => d
  | .temp _ => c

def act (w : Style K) (p : Plane K) :=
  Plane.mk p.full (w.hold p.fst p.snd) (w.give p.fst p.snd)

theorem send (w : Style K) (c d : K) :
    w.hold (w.left c d) (w.right c d) = c ∧ w.give (w.left c d) (w.right c d) = d := by
  cases w <;> simp [hold,give,left,right]

theorem back (w : Style K) (x y : K) :
    w.left (w.hold x y) (w.give x y) = x ∧ w.right (w.hold x y) (w.give x y) = y := by
  cases w <;> simp [hold,give,left,right]

theorem scale (w : Style K) (c d z : K) :
    w.left (c*z) (d*z) = w.left c d*z ∧ w.right (c*z) (d*z) = w.right c d*z := by
  cases w <;> simp [left,right,add_mul,mul_assoc]

theorem sent (q : p.Has x y) (w : Style K) :
    (w.act p).Has (w.hold x y) (w.give x y) := by
  rcases q with t|⟨t,rfl,rfl⟩
  · exact .inl t
  refine .inr ⟨t,?_⟩
  cases w <;> simp [act,hold,give,sub_mul,mul_assoc]

theorem received (q : (w.act p).Has c d) :
    p.Has (w.left c d) (w.right c d) := by
  rcases q with t|⟨t,rfl,rfl⟩
  · exact .inl t
  refine .inr ⟨t,?_⟩
  rw [(w.scale _ _ _).1,(w.scale _ _ _).2]
  exact ⟨congrArg (· * t) (w.back _ _).1,congrArg (· * t) (w.back _ _).2⟩

end Style

/-- The first call compares the new color u against d, or vice versa. -/
def flip (e : Bool) (u d : K) := if e then d else u

def enter (e : Bool) (u d : Bool) : Plane K :=
  if e then .prod d u else .prod u d

theorem enter_iff :
    (enter e f g).Has (flip e u d) (flip e d u) ↔ Can f u ∧ Can g d := by
  cases e <;> simp [enter,Plane.mem_prod,flip,and_comm]

theorem recover (e : Bool) (x y : K) :
    flip e (flip e x y) (flip e y x) = x := by cases e <;> rfl

theorem flip_scale (e : Bool) (x y z : K) :
    flip e (x*z) (y*z) = flip e x y * z := by cases e <;> rfl

end Cull

end
end FastLDMI.Arms.TJ
