import FastLDMI.Audit.Matoya.Header
import FastLDMI.Audit.Field.Fixed

/-!
# Which literal is used by each loop

Each phase has one fixed shift bit. In particular neither the original
private lengths nor the loop counter have to be tested to select the
literal. The first and last programs change phase at their outermost
sequence point. The other two never change phase. All assertions below
cover the full control, including arms of conditionals not taken.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open FieldCheck
variable {D : Dimensions} {b : Bool} {L : ℕ} {o : Ops K ℚ}

def Literal (K : Type) (D : Dimensions) (b : Bool) {I : Type} {d : Axis I}
    (k : LoopBound d) : Prop :=
  ∀ h : Report K ℕ, HeaderStep D k h ↔ h = measure D (header b k.size.expr)

theorem literal {d : Axis I} {k : LoopBound d} (x : k.params = expand D b) :
    Literal K D b k :=
  fun _ => ⟨fun y => y.unique ⟨b,x,rfl⟩,fun y => ⟨b,x,y⟩⟩

def Assigned (D : Dimensions) (b : Bool) {A B : Type} {f : A → B} (p : Code o f) : Prop :=
  match p with
  | .atom _ | .reciprocal => True
  | .pair u v | .seq u v => Assigned D b u ∧ Assigned D b v
  | .cond c u v | .casesOpt c u v | .casesSum c u v =>
      Assigned D b c ∧ Assigned D b u ∧ Assigned D b v
  | .tab _ k p => Literal K D b k ∧ Assigned D b p
  | .scan _ k _ u p => Literal K D b k ∧ Assigned D b u ∧ Assigned D b p

inductive TwoPhases (D : Dimensions) (a b : Bool) :
    {A B : Type} → {f : A → B} → Code o f → Prop
  | sequential {A B C : Type} {f : A → B} {g : B → C} {u : Code o f} {v : Code o g} :
      Assigned D a u → Assigned D b v → TwoPhases D a b (.seq u v)

theorem assigns {f : A → B} {p : Code o f} (x : p.short (expand D b) L) :
    Assigned D b p := by
  induction p with
  | atom | reciprocal => trivial
  | seq _ _ u v | pair _ _ u v => exact ⟨u x.1,v x.2⟩
  | cond _ _ _ c u v | casesOpt _ _ _ c u v | casesSum _ _ _ c u v =>
    exact ⟨c x.1,u x.2.1,v x.2.2⟩
  | tab _ _ _ t => exact ⟨literal x.1,t x.2.2⟩
  | scan _ _ _ _ _ u v => exact ⟨literal x.1,u x.2.2.1,v x.2.2.2⟩

open Reduction Reduction.Physical

theorem four_headers (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    let D := Dimensions.mk n x y
    let w := shape K n x y
    TwoPhases D false true (front K n x y) ∧
      Assigned D true w.prepare.code ∧ Assigned D true w.finish.code ∧
      TwoPhases D true false (back K n x y) := by
  let D := Dimensions.mk n x y
  let w := shape K n x y
  let v := grid K ℚ n (x+1) (y+1)
  have g := assigns (D:=D) (b:=false) (Skew.CodeGen.grow K ℚ n x y).short
  have t := assigns (D:=D) (b:=true) (Compile.transform v).short
  have p := assigns (D:=D) (b:=true) w.prepare.short
  have q := assigns (D:=D) (b:=true) w.finish.short
  have a := assigns (D:=D) (b:=true) (Compile.answer v).short
  have s := assigns (D:=D) (b:=false) (Skew.CodeGen.shrink K ℚ n x y).short
  exact ⟨⟨g,True.intro,t⟩,p,q,a,s⟩

end FastLDMI.Audit.Matoya
