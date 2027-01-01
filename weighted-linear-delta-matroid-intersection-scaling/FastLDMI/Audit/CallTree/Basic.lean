import FastLDMI.Audit.CallTree.Values

/-! # Alignment, length limits and endpoint updates -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


open Engine (Cmd)
abbrev Arrows (E : Engine t m I K X) :=
  Node t m X → Node t m X → Log E → Prop
abbrev Trials (E : Engine t m I K X) :=
  Node t m X → Node t m X → (Fin m → ℕ) → Log E → Prop

variable (E : Engine t m I K X) (x : Node t m X) (P : Mask m)
  (ind : Bool) (c : Option ℕ) (d : Fin m → ℕ)

def alignPre :=
  instructions E [.load,.load] ++ operations E (norm E x) ++ instructions E [.store,.store]

def askPre :=
  instructions E [.load,.load,.load] ++ operations E (ceilings x c) ++ instructions E [.store,.store]

def upPre :=
  instructions E [.load,.load,.load,.load] ++ operations E (move x d) ++ instructions E [.store,.store]

def askCommand : Cmd t m := .width P ind (ceilings x c).value

def upCommand : Cmd t m := .raise P ind d (move x d).value.2

inductive Align : Arrows E where
  | go {x y p} (run : E.call x (.align (norm E x).value) y p) :
      Align x ⟨(norm E x).value,y⟩ (alignPre E x ++ issue run)

inductive Ask (P : Mask m) (ind : Bool) (c : Option ℕ) : Trials E where
  | go {x y p} (run : E.call x (askCommand x P ind c) y p) :
      Ask P ind c x ⟨x.tree,y⟩ (E.views.answer y) (askPre E x c ++ issue run)

inductive Up (P : Mask m) (ind : Bool) (d : Fin m → ℕ) : Arrows E where
  | go {x y p} (run : E.call x (upCommand x P ind d) y p) :
      Up P ind d x ⟨(move x d).value.1,y⟩ (upPre E x d ++ issue run)

theorem alignPre_eq : tally (alignPre E x) =
    Clock.fields 2 2 0 + Clock.value (E.normalize x) := by
  simp only [alignPre,tally_append,tally_operations,tally_instructions,norm_eq]
  apply clock_eq <;> simp [Clock.fields,Clock.value]
  omega

theorem askPre_eq : tally (askPre E x c) =
    Clock.fields 3 2 0 + Clock.value (Engine.limits x c) := by
  simp only [askPre,tally_append,tally_operations,tally_instructions,ceilings_eq]
  apply clock_eq <;> simp [Clock.fields,Clock.value]
  omega

theorem upPre_eq : tally (upPre E x d) =
    Clock.fields 4 2 0 + Clock.value (Engine.results x d) := by
  simp only [upPre,tally_append,tally_operations,tally_instructions,move_eq]
  apply clock_eq <;> simp [Clock.fields,Clock.value]
  omega

theorem askCommand_eq : askCommand x P ind c = Engine.askCommand x P ind c := by
  rw [askCommand,ceilings_out]
  rfl

theorem upCommand_eq : upCommand x P ind d = Engine.upCommand x P ind d := by
  rw [upCommand,move_out]
  rfl

end FastLDMI.CallTree
