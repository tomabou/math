import FastLDMI.Execution.Recording.Data
import FastLDMI.Audit.DigitSteps.Atoms

/-! # The tag and individual operands of a scaling operation -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

open Scaling.DigitSteps
private abbrev Fields := ℕ × ℕ × ℕ × ℤ × ℤ × Bool × Bool

private def opFields : Op → Fields
  | .copy => (0,0,0,0,0,false,false)
  | .left => (1,0,0,0,0,false,false)
  | .right => (2,0,0,0,0,false,false)
  | .read a b => (3,a,b,0,0,false,false)
  | .literal a => (4,a,0,0,0,false,false)
  | .add x y => (5,0,0,x,y,false,false)
  | .sub x y => (6,0,0,x,y,false,false)
  | .mul x y => (7,0,0,x,y,false,false)
  | .half x => (8,0,0,x,0,false,false)
  | .lt x y => (9,0,0,x,y,false,false)
  | .le x y => (10,0,0,x,y,false,false)
  | .negate p => (11,0,0,0,0,p,false)
  | .both p q => (12,0,0,0,0,p,q)
  | .writeLeft => (13,0,0,0,0,false,false)
  | .writeRight => (14,0,0,0,0,false,false)
  | .pass => (15,0,0,0,0,false,false)
  | .branch p => (16,0,0,0,0,p,false)
  | .reserve a => (17,a,0,0,0,false,false)
  | .seed a => (18,a,0,0,0,false,false)
  | .zeroCursor => (19,0,0,0,0,false,false)
  | .check a p => (20,a,0,0,0,p,false)
  | .address a => (21,a,0,0,0,false,false)
  | .store a => (22,a,0,0,0,false,false)
  | .accumulate a p q => (23,a,0,0,0,p,q)
  | .increment a => (24,a,0,0,0,false,false)
  | .close => (25,0,0,0,0,false,false)
  | .loopTest p => (26,0,0,0,0,p,false)

private def takeFields (x : Fields) : Op :=
  let (k,a,b,x,y,p,q) := x
  match k with
  | 0 => .copy
  | 1 => .left
  | 2 => .right
  | 3 => .read a b
  | 4 => .literal a
  | 5 => .add x y
  | 6 => .sub x y
  | 7 => .mul x y
  | 8 => .half x
  | 9 => .lt x y
  | 10 => .le x y
  | 11 => .negate p
  | 12 => .both p q
  | 13 => .writeLeft
  | 14 => .writeRight
  | 15 => .pass
  | 16 => .branch p
  | 17 => .reserve a
  | 18 => .seed a
  | 19 => .zeroCursor
  | 20 => .check a p
  | 21 => .address a
  | 22 => .store a
  | 23 => .accumulate a p q
  | 24 => .increment a
  | 25 => .close
  | _ => .loopTest p

instance : Layout K Op :=
  retype K opFields (by
    have h : Function.LeftInverse takeFields opFields := by intro o; cases o <;> rfl
    exact h.injective)

end
end FastLDMI.Recording
