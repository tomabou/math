import FastLDMI.Execution.Recording.Pairing

/-! # Compile-time trees of separate integer literals -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

/-- Fixed numerical parameters have no field-element leaves. -/
abbrev Source := Datum Empty

class Reader (A : Type) [Layout Empty A] where
  parse : Source → Option A
  reads : ∀ x : A, parse (record Empty x) = some x

variable {X Y : Type}

def parse (X : Type) [Layout Empty X] [Reader X] : Source → Option X :=
  Reader.parse

@[simp] theorem reads [Layout Empty X] [Reader X] (x : X) :
    parse X (record Empty x) = some x :=
  Reader.reads x

instance : Reader ℕ where
  parse
    | .natural i => some i
    | _ => none
  reads _ := rfl

instance : Reader ℤ where
  parse
    | .integer i => some i
    | _ => none
  reads _ := rfl

instance [Layout Empty X] [Layout Empty Y] [Reader X] [Reader Y] : Reader (X × Y) where
  parse
    | .pair v w => do
      let x ← parse X v
      let y ← parse Y w
      return (x,y)
    | _ => none
  reads := by
    rintro ⟨x,y⟩
    change ((parse X (record Empty x)).bind fun x =>
      (parse Y (record Empty y)).bind fun y => some (x,y)) = _
    rw [reads,reads]
    rfl

def parseList (f : Source → Option X) : Source → Option (List X)
  | .empty => some []
  | .pair v w => do
    let x ← f v
    let l ← parseList f w
    return x::l
  | _ => none

instance [Layout Empty X] [Reader X] : Reader (List X) where
  parse := parseList (parse X)
  reads l := by
    change parseList (parse X) (spine (l.map (record Empty))) = _
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,spine,parseList,reads,ih]
      rfl

end
end FastLDMI.Recording
