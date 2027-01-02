import NR15.Run.Fork

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S W U : Type} {B : ℕ} {K ρ : ℝ} {f : X → Bool} {idle : X} {nilY : Y}

namespace Gear
variable {g : Gear F S X Y} {b : Gear F W X Y} {c₀ : Gear F U X Y}
  {s u v : S} {i : ℕ} {r : Option X} {xs ys : List X}
  {e : Setting S X Y}

abbrev Choice (S W : Type) := Bool × S × W

def ask (g : Gear F S X Y) (b : Gear F W X Y) (a : Choice S W) :=
  if a.1 then g.need a.2.1 else b.need a.2.2

def leftArg (a : Choice S W × X) := (a.1.2.1,a.2)
def rightArg (a : Choice S W × X) := (a.1.2.2,a.2)

def withLeft (x : (Choice S W × X) × ((S × ℕ) × Y)) :
    (Choice S W × ℕ) × Y :=
  (((true,x.2.1.1,x.1.1.2.2),x.2.1.2),x.2.2)
def withRight (x : (Choice S W × X) × ((W × ℕ) × Y)) :
    (Choice S W × ℕ) × Y :=
  (((false,x.1.1.2.1,x.2.1.1),x.2.1.2),x.2.2)
def dualStep (g : Gear F S X Y) (b : Gear F W X Y) (x : Choice S W × X) :=
  if x.1.1 then withLeft (x,g.update (leftArg x)) else withRight (x,b.update (rightArg x))
def dualFee (g : Gear F S X Y) (b : Gear F W X Y) (x : Choice S W × X) :=
  if x.1.1 then g.limit (leftArg x) else b.limit (rightArg x)

def dualWrite (g : Gear F S X Y) (b : Gear F W X Y) : Print (Choice S W) X Y :=
  fun x u t => 1 ≤ t ∧ if x.1.2.1 then g.write ((x.1.1,x.1.2.2.1),x.2) u t
    else b.write ((x.1.1,x.1.2.2.2),x.2) u t

theorem both_write (g : Gear F S X Y) (b : Gear F W X Y) : Bill F (dualWrite g b) := by
  apply Bill.uniform
  intro I a u T h
  have k : Budget T := fun i => (h i).1
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  apply Paid.split k y.fst.snd.fst
  · exact (((y.fst.fst.pair y.fst.snd.snd.fst).pair y.snd).pull Subtype.val).seq
      (g.issue.paid fun i => by simpa only [ite_eq_left i.property] using (h i.val).2)
  exact (((y.fst.fst.pair y.fst.snd.snd.snd).pair y.snd).pull Subtype.val).seq
    (b.issue.paid fun i => by simpa only [ite_eq_right i.property] using (h i.val).2)

def mux (g : Gear F S X Y) (b : Gear F W X Y) : Gear F (Choice S W) X Y where
  need := ask g b
  ready := Fixed.var.fst.branch (Fixed.var.snd.fst.seq g.ready) (Fixed.var.snd.snd.seq b.ready)
  update := dualStep g b
  limit := dualFee g b
  pay := Quick.choice Fixed.var.fst.fst
    (g.pay.use (show Fixed F (leftArg (X:=X) (S:=S) (W:=W)) by circuit)
      (show Fixed F (withLeft (X:=X) (S:=S) (W:=W) (Y:=Y)) by circuit))
    (b.pay.use (show Fixed F (rightArg (X:=X) (S:=S) (W:=W)) by circuit)
      (show Fixed F (withRight (X:=X) (S:=S) (W:=W) (Y:=Y)) by circuit))
  write := dualWrite g b
  issue := both_write g b

theorem Plug.left (w : W) : Plug g (mux g b) (fun s => (true,s,w)) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun t h => ⟨t,?_⟩⟩
  exact h

theorem Plug.right (v : S) : Plug b (mux g b) (fun w => (false,v,w)) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun t h => ⟨t,?_⟩⟩
  exact h

theorem Plug.id : Plug g g (fun s => s) :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ h => h⟩
end Gear
end Flow

end NR15.Run
