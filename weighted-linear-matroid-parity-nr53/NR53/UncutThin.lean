import NR53.UncutPocket
import NR53.CabinetCharge

/-! Projection of the proof state to the information stored by the controller. Only the current pile cell is written when an axis is pushed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut
open Front Front.Look
variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
  {I : Type*} {T : I → ℝ} {z : Cabinet F} {a : MapData F} {u : Data F}
  {x : I → Cabinet F} {b : I → MapData F} {d : I → ℕ} {r : I → Packet F}
  {w : I → Mid F} {v : Held.Frame F} {s : Pocket F}

def thinData (x : Data F) : Data F :=
  (x.1,x.2.1,(fun _ _ => 0),x.2.2.2)

def thinPacket (r : Packet F) : Packet F :=
  (((thinData r.1.1.1,r.1.1.2),r.1.2.1,r.1.2.2.1,fun _ => 0),0,fun _ _ => 0)

def thinFrame (w : FrameAt F) : FrameAt F :=
  (w.1,w.2.1,w.2.2.1,thinData w.2.2.2.1,w.2.2.2.2)

def thinPile (g : Pile F) : Pile F :=
  (g.1,g.2.1,fun i => thinFrame (g.2.2 i))

def thinMarked (m : Bool × Pile F) := (m.1,thinPile m.2)

def thin (z : Cabinet F) : Cabinet F :=
  (thinPacket z.1,fun i => thinPile (z.2 i))

def thinMid (z : Mid F) : Mid F :=
  (thinPacket z.1,fun i => thinMarked (z.2 i))

def forward (x : Cabinet F) (a : MapData F) (t : ℕ) : Mid F :=
  let q := shiftAll x a t
  (thinPacket q.1,q.2)

def backward (m : Mid F) : Cabinet F :=
  let q := restoreAll m
  (thinPacket q.1,q.2)

theorem thin_add (g : Pile F) (l j : ℕ) (v : F) (x : Data F) (i : ℕ) :
    Pile.add (thinPile g) l j v (thinData x) i = thinPile (Pile.add g l j v x i) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  simp only [Pile.add,Pile.accumulate,thinPile,store]
  split <;> rfl

theorem thin_install (b : Mem Bool) (u : Data F) (i t : ℕ) (g : Pile F)
    (e : factorAt (unplug a) i = factorAt a i) :
    install b (thinData u) (unplug a) t i (thinPile g) =
      thinMarked (install b u a t i g) := by
  have f : pinAt (thinData u) (unplug a) i = pinAt u a i := rfl
  have w : wideAt (unplug a) i = wideAt a i := rfl
  have r : rateAt (unplug a) i = rateAt a i := rfl
  simp only [install,f,w,r,e,show (thinData u).2.1 = u.2.1 from rfl,
    show (thinPile g).1 = g.1 from rfl,thin_add]
  split_ifs <;> rfl
end NR53.Phys.Uncut
