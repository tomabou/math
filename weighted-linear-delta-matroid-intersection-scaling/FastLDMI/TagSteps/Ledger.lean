import FastLDMI.TagSteps.Decode
import FastLDMI.TagSteps.Contact

/-! The pole bits and the validity bits are already in the endpoint registers. The selected branch reads at most one dense matrix cell. Negation is deferred until finish. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

structure Signed (K : Type) where
  minus : Bool
  mag : K

def Signed.realize (s : Signed K) := if s.minus then -s.mag else s.mag

def Face.isPole : Face I T → Bool
  | .pole _ => true
  | _ => false

def arm (F : Matrix T W K) (t : T) (i : Option W) : TermOp g T K K :=
  match i with
  | some i => .arm F t i
  | none => .digit false

def base (E : Matrix T T K) (F : Matrix T W K) (x y : Decoded W I T)
    (c : K) : Stage g T K (Signed K) :=
  let s : List (Step g T K) := [.branch x.face.isPole,.branch y.face.isPole]
  match x.face,y.face with
  | .pole t,.pole u =>
    let z : TermOp g T K _ := .pole E t u
    ⟨⟨false,z.eval⟩,s ++ [.op z]⟩
  | .pole t,_ =>
    let z := arm (g:=g) F t y.seat
    ⟨⟨false,z.eval⟩,s ++ [.branch y.seat.isSome,.op z]⟩
  | _,.pole u =>
    let z := arm (g:=g) F u x.seat
    ⟨⟨true,z.eval⟩,s ++ [.branch x.seat.isSome,.op z]⟩
  | _,_ => ⟨⟨true,c⟩,s ++ [.hold c]⟩

theorem arm_eval (F : Matrix T W K) (t : T) (i : Option W) :
    (arm (g:=g) F t i).eval = Tag.readF F t i := by
  cases i <;> rfl

omit [Field K] [DecidableEq W] [DecidableEq I] in
theorem arm_count (F : Matrix T W K) (t : T) (i : Option W) :
    (arm (g:=g) F t i).events.length ≤ 7 := by
  cases i with
  | none => exact show 1 ≤ 7 by decide
  | some => exact show 7 ≤ 7 by decide

theorem base_bound (E : Matrix T T K) (F : Matrix T W K) (x y : Decoded W I T) (c : K) :
    (base (g:=g) E F x y c).events.length ≤ 10 := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  cases x <;> cases y <;>
    first
    | exact show 9 ≤ 10 by decide
    | exact show 3 ≤ 10 by decide
    | simp only [base,Stage.events,List.flatMap_append,List.length_append,List.flatMap_cons,
        List.flatMap_nil,Step.events,List.append_nil]
      exact Nat.add_le_add_left (Nat.add_le_add_left (arm_count (g:=g) F _ _) 1) 2

def mainValue (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (x y : Tag g T) (c : K) : K :=
  match x,y with
  | .pole t,.pole u => E t u
  | .pole t,_ => Tag.readF F t (Tag.stop a y)
  | _,.pole u => -(Tag.readF F u (Tag.stop a x))
  | _,_ => -c

theorem base_value (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (x y : Tag g T) (c : K) :
    (base (g:=g) E F (decode (K:=K) a x).value (decode (K:=K) a y).value c).value.realize =
      mainValue a E F x y c := by
  cases x <;> cases y <;>
    simp only [base,decode,Signed.realize,mainValue,arm_eval,
      Bool.false_eq_true,if_false,if_true] <;>
    simp only [TermOp.eval,Tag.stop,Subtype.ext_iff,decide_eq_true_eq]

end
end FastLDMI.TagSteps

/-! The final arithmetic takes a possible negation, subtracts the forward alert and adds the reverse alert. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

def finish (s : Signed K) (l r : K) : Stage g T K K :=
  let t : TermOp g T K _ := .neg s.mag
  let z := if s.minus then t.eval else s.mag
  let p : TermOp g T K _ := .sub z l
  let q : TermOp g T K _ := .add p.eval r
  let pre : List (Step g T K) := [.hold s.mag,.branch s.minus]
  let out := q.eval
  ⟨out,pre ++ (if s.minus then [.op t] else []) ++ [.op p,.op q,.save out]⟩

theorem finish_bound (s : Signed K) (l r : K) :
    (finish (g:=g) (T:=T) s l r).events.length ≤ 6 := by
  rcases s with ⟨b,t⟩
  cases b with
  | false => exact show 5 ≤ 6 by decide
  | true => exact show 6 ≤ 6 by decide

theorem finish_value (s : Signed K) (l r : K) :
    (finish (g:=g) (T:=T) s l r).value = s.realize - l + r := rfl

end
end FastLDMI.TagSteps

/-! A ledger keeps the contact between the endpoint reads and the four continuation stages. Its cost is the actual number of primitive events. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

variable {U : Type}

structure Ledger (g : W → I) (U V T K : Type) where
  left : Stage g T K (Decoded W I T)
  right : Stage g T K (Decoded W I T)
  cell : Cell U V K
  basis : Stage g T K (Signed K)
  forward : Stage g T K K
  reverse : Stage g T K K
  out : Stage g T K K

def Ledger.events (t : Ledger g U V T K) :=
  t.left.events ++ t.right.events ++ t.cell.events ++ t.basis.events ++
    t.forward.events ++ t.reverse.events ++ t.out.events

def Ledger.result (t : Ledger g U V T K) := MM.Result.mk t.out.value t.events.length

def complete (E : Matrix T T K) (F : Matrix T W K)
    (l r : Stage g T K (Decoded W I T)) (c : Cell U V K) : Ledger g U V T K :=
  let z := base (g:=g) E F l.value r.value c.value
  let d := signal (g:=g) (K:=K) l.value.face r.value.face
  let u := signal (g:=g) (K:=K) r.value.face l.value.face
  let w := finish (g:=g) (T:=T) z.value d.value u.value
  ⟨l,r,c,z,d,u,w⟩

theorem complete_value (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (x y : Tag g T) (c : Cell U V K) :
    (complete E F (decode a x) (decode a y) c).result.value =
      mainValue a E F x y c.value - Tag.alert K a x y + Tag.alert K a y x := by
  simp only [Ledger.result,complete,finish_value,base_value,signal_eq]

private theorem sum_bound {l r c b d u w : ℕ}
    (hl : l ≤ 10) (hr : r ≤ 10) (hb : b ≤ 10)
    (hd : d ≤ 12) (hu : u ≤ 12) (hw : w ≤ 6) :
    l+r+c+b+d+u+w ≤ c+60 := by omega

theorem complete_bound (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (x y : Tag g T) (c : Cell U V K) :
    (complete E F (decode a x) (decode a y) c).result.cost ≤ c.result.cost + 60 := by
  simp only [Ledger.result,Ledger.events,complete,List.length_append,Cell.result]
  apply sum_bound <;>
    first | apply decode_bound | apply base_bound | apply signal_bound | apply finish_bound

end
end FastLDMI.TagSteps
