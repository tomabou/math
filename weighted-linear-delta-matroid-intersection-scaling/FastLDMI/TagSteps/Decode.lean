import FastLDMI.TagSteps.Contact

/-! Scalar operands for the local entry code. Labels, sites, matrix row and column addresses, signs and field operands occur in the executed log. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

inductive TermOp (g : W → I) (T K : Type) : Type → Type where
  | head (a : Heads g) (j : I) : TermOp g T K W
  | eqSite (i j : W) : TermOp g T K Bool
  | eqLabel (i j : I) : TermOp g T K Bool
  | pole (E : Matrix T T K) (t u : T) : TermOp g T K K
  | arm (F : Matrix T W K) (t : T) (i : W) : TermOp g T K K
  | neg (x : K) : TermOp g T K K
  | sub (x y : K) : TermOp g T K K
  | add (x y : K) : TermOp g T K K
  | digit (b : Bool) : TermOp g T K K

def TermOp.eval : {A : Type} → TermOp g T K A → A
  | _,.head a j => (a j).val
  | _,.eqSite i j => decide (i = j)
  | _,.eqLabel i j => decide (i = j)
  | _,.pole E t u => E t u
  | _,.arm F t i => F t i
  | _,.neg x => -x
  | _,.sub x y => x-y
  | _,.add x y => x+y
  | _,.digit b => if b then 1 else 0

def TermOp.events : {A : Type} → TermOp g T K A → List Steps.Event
  | _,.head .. => [.load,.index,.fetch]
  | _,.eqSite .. | _,.eqLabel .. => [.compare]
  | _,.pole .. | _,.arm .. => [.load,.load,.load,.index,.fetch,.index,.fetch]
  | _,.neg .. | _,.sub .. | _,.add .. => [.field]
  | _,.digit .. => [.literal]

inductive Face (I T : Type) where
  | pole (t : T)
  | hub (j : I)
  | atom (j : I) (hit : Bool)

structure Decoded (W I T : Type) where
  face : Face I T
  seat : Option W

inductive Step (g : W → I) (T K : Type) : Type 1 where
  | op {A : Type} (a : TermOp g T K A)
  | tag (x : Tag g T)
  | dispatch (x : Tag g T)
  | channel (j : I)
  | position (i : W)
  | terminal (t : T)
  | flag (b : Bool)
  | face (x : Face I T)
  | route (x : Face I T)
  | branch (b : Bool)
  | seat (s : Option W)
  | hold (z : K)
  | save (z : K)

def Step.events : Step g T K → List Steps.Event
  | .op a => a.events
  | .tag _ | .face _ => [.tag]
  | .dispatch _ | .route _ => [.jump]
  | .channel _ | .position _ | .terminal _ | .flag _ | .hold _ => [.load]
  | .branch _ => [.branch]
  | .seat _ | .save _ => [.store]

structure Stage (g : W → I) (T K A : Type) where
  value : A
  log : List (Step g T K)

def Stage.events {A : Type} (x : Stage g T K A) := x.log.flatMap Step.events

end
end FastLDMI.TagSteps

/-! Decode each endpoint once. The atom equality flag stays available for the two directed alerts. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

def decode (a : Heads g) (x : Tag g T) : Stage g T K (Decoded W I T) :=
  match x with
  | .pole t => ⟨⟨.pole t,none⟩,[.tag x,.dispatch x,.terminal t,.seat none]⟩
  | .hub j =>
    let h : TermOp g T K _ := .head a j
    let u := some h.eval
    ⟨⟨.hub j,u⟩,[.tag x,.dispatch x,.channel j,.op h,.seat u]⟩
  | .atom j i =>
    let h : TermOp g T K _ := .head a j
    let b : TermOp g T K _ := .eqSite i.val h.eval
    let hit := b.eval
    let u := if hit then none else some i.val
    ⟨⟨.atom j hit,u⟩,
      [.tag x,.dispatch x,.channel j,.position i.val,.op h,.op b,.branch hit,.seat u]⟩

theorem decode_bound (a : Heads g) (x : Tag g T) :
    (decode (K:=K) a x).events.length ≤ 10 := by
  cases x with
  | pole => exact show 4 ≤ 10 by decide
  | hub => exact show 7 ≤ 10 by decide
  | atom => exact show 10 ≤ 10 by decide

theorem decode_stop (a : Heads g) (x : Tag g T) :
    (decode (K:=K) a x).value.seat = Tag.stop a x := by
  cases x <;> simp only [decode,Tag.stop,TermOp.eval,Subtype.ext_iff,decide_eq_true_eq]

end
end FastLDMI.TagSteps

/-! A directed alert inspects the two cached tags and compares the group labels once. Its only site test is the flag left by decode. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

def signal (x y : Face I T) : Stage g T K K :=
  let route : List (Step g T K) := [.face x,.route x,.face y,.route y]
  match x,y with
  | .hub j,.atom k hit =>
    let e : TermOp g T K _ := .eqLabel j k
    let same := e.eval
    let active := same && hit
    let z : TermOp g T K _ := .digit active
    let out := z.eval
    ⟨out,route ++ [.channel j,.channel k,.flag hit,.op e,
      .branch same,.branch active,.op z,.save out]⟩
  | _,_ =>
    let z : TermOp g T K _ := .digit false
    let out := z.eval
    ⟨out,route ++ [.op z,.save out]⟩

theorem signal_bound (x y : Face I T) :
    (signal (g:=g) (K:=K) x y).events.length ≤ 12 := by
  cases x <;> cases y <;>
    first | exact show 6 ≤ 12 by decide | exact show 12 ≤ 12 by decide

theorem signal_eq (a : Heads g) (x y : Tag g T) :
    (signal (g:=g) (K:=K) (decode (K:=K) a x).value.face
      (decode (K:=K) a y).value.face).value = Tag.alert K a x y := by
  cases x <;> cases y <;>
    simp [decode,signal,Tag.alert,TermOp.eval,Subtype.ext_iff]

end
end FastLDMI.TagSteps
