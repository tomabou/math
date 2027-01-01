import FastLDMI.Audit.OverlaySteps.Scalar

/-! Fixed tag tests on the initial input. -/
namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI

variable {T I R K A B C D U : Type} {z : Schedule T I R}
    [Field K] [DecidableEq K]
    {n m k : ℕ}
    {f : A → B} {g : A → C} {h : B → C} {p : A → Prop}

namespace Realize
open Format
variable {a : Format A} {b : Format B}

def inL (P₁ : Type) {e : Cell z K f n} (P : Realize a (direct B) e) :
    Realize a (direct (B ⊕ P₁)) (e.use (.inL (B := P₁))) :=
  P.seq ⟨fun x => ⟨Sum.inl x,[.tag]⟩,fun _ => rfl,fun _ => rfl⟩

def inR (P₁ : Type) {e : Cell z K f n} (P : Realize a (direct B) e) :
    Realize a (direct (P₁ ⊕ B)) (e.use (.inR (A := P₁))) :=
  P.seq ⟨fun x => ⟨Sum.inr x,[.tag]⟩,fun _ => rfl,fun _ => rfl⟩

def someOf {e : Cell z K f n} (P : Realize a (direct B) e) :
    Realize a (direct (Option B)) (e.use .present) :=
  P.seq ⟨fun x => ⟨some x,[.tag]⟩,fun _ => rfl,fun _ => rfl⟩

def noneOf (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] (a : Format A) (B : Type) :
    Realize a (direct (Option B)) (Cell.op (A := A) (z := z) (K := K) (.absent (B := B))) :=
  ⟨fun _ => ⟨none,[.tag]⟩,fun _ => rfl,fun _ => rfl⟩

def sumCases {w : A → C ⊕ D} {l : A × C → B} {r : A × D → B}
    {e : Cell z K w n} {s : Cell z K l m} {t : Cell z K r k}
    (P : Realize a (direct (C ⊕ D)) e)
    (L : Realize (a.pair (direct C)) b s) (Q : Realize (a.pair (direct D)) b t) :
    Realize a b (e.cases s t) where
  run x :=
    let w := P.run x
    let y := match w.value with
      | Sum.inl p => L.run (x,p)
      | Sum.inr p => Q.run (x,p)
    ⟨y.value,w.tape ++ [.tag,.branch,.read] ++ y.tape⟩
  value x := by
    have h : (P.run x).value = w (a.view x) := P.value x
    rw [←h]
    dsimp only
    cases (P.run x).value with
    | inl y => exact L.value (x,y)
    | inr y => exact Q.value (x,y)
  time x := by
    have h : (P.run x).value = w (a.view x) := P.value x
    rw [Cell.time,←h,←P.time]
    dsimp only
    cases (P.run x).value <;>
      simp only [Log.time,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    · rename_i y; exact congrArg (fun k : ℕ => (P.run x).time+3+k) (L.time (x,y))
    · rename_i y; exact congrArg (fun k : ℕ => (P.run x).time+3+k) (Q.time (x,y))

def opts {w : A → Option C} {r : A × C → B}
    {e : Cell z K w n} {s : Cell z K f m} {t : Cell z K r k}
    (P : Realize a (direct (Option C)) e)
    (L : Realize a b s) (Q : Realize (a.pair (direct C)) b t) :
    Realize a b (e.option s t) where
  run x :=
    let w := P.run x
    let y := match w.value with
      | none => L.run x
      | some p => Q.run (x,p)
    ⟨y.value,w.tape ++ [.tag,.branch,.read] ++ y.tape⟩
  value x := by
    have h : (P.run x).value = w (a.view x) := P.value x
    rw [←h]
    dsimp only
    cases (P.run x).value with
    | none => exact L.value x
    | some y => exact Q.value (x,y)
  time x := by
    have h : (P.run x).value = w (a.view x) := P.value x
    rw [Cell.time,←h,←P.time]
    dsimp only
    cases (P.run x).value <;>
      simp only [Log.time,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    · exact congrArg (fun k : ℕ => (P.run x).time+3+k) (L.time x)
    · rename_i y; exact congrArg (fun k : ℕ => (P.run x).time+3+k) (Q.time (x,y))

end Realize
end FastLDMI.Audit.OverlaySteps
