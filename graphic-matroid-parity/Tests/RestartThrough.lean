import Tests.RestartPivots

/-!
# Crossing the fourth step on the first chain

At the center one may choose the private row r5 in place of U0.
Both the terminal D0 and the intermediate zero copy z4 have a private
link to r5. This calculation uses the intermediate copy, reaches
height five, and checks the four remaining direct pivots. The column
choices are input. The first source block is a nonidentity involution.
-/

namespace GMP.RestartThrough

open RestartPivots RestartPivots.Slot

/-- Use the shell-first links and retain the link for the zero copy too. -/
def contact : Table := fun x y =>
  entry .shell x y || (x == r5 && y == z4) || (x == z4 && y == r5)

theorem at_center :
    block contact (z3,r5) (r4,D0) = eye ∧
    block contact (z3,r5) (r4,z4) = eye ∧
    block contact (z3,U0) (r4,z4) = ((true,false),(false,false)) := by decide

/-- The realized fourth record now pairs r4 with z4. -/
def partner : Slot → Slot
  | r4 => z4
  | z4 => r4
  | D0 => D0
  | x => mate .shell x

def advance (a : Duo) : Duo := (partner a.1,partner a.2)

abbrev Vec := Bool × Bool

def add (a b : Block) : Block :=
  ((Bool.xor a.1.1 b.1.1,Bool.xor a.1.2 b.1.2),
   (Bool.xor a.2.1 b.2.1,Bool.xor a.2.2 b.2.2))

def dot (x y : Vec) := Bool.xor (x.1 && y.1) (x.2 && y.2)

def mul (a b : Block) : Block :=
  let c := (b.1.1,b.2.1)
  let d := (b.1.2,b.2.2)
  ((dot a.1 c,dot a.1 d),(dot a.2 c,dot a.2 d))

def proposed : List (Duo × Duo) :=
  [((p,L0),(W0,N0)),((r2,G0),(V1,X0)),((r3,xi),(U1,Y0)),((r4,z4),(Z1,Z0))]

/-- The first block A is its own inverse in every layer. Check this
before using the Schur complement D + C A B. -/
def inspect (i : Nat) (a c : Duo) :
    List (Duo × Duo) → List (Bool × Block × Block)
  | [] => []
  | (b,d) :: rest =>
    let next := advance b
    let more := advance d
    let A := block contact a b
    let B := block contact a d
    let C := block contact c b
    let D := block contact c d
    let ok := atLevel i a c && atLevel (7-i) b d && mul A A == eye &&
      (i != 3 || (next == b.swap && more == d.swap))
    (ok,A,add D (mul (mul C A) B)) :: inspect (i+1) next more rest

theorem pivots :
    inspect 0 (s0,s5) (sg,si) proposed =
      (true,((true,false),(true,true)),eye) :: List.replicate 3 (true,eye,eye) := by
  decide

end GMP.RestartThrough
