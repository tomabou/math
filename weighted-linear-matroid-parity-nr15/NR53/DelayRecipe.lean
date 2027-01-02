import NR53.ViewCert
import NR53.Paid

/-! A typed read recipe. Ordinary code can operate only on the backing input and indices. Handles read from the separate opaque vector can be returned, but never fed back into code within the recipe. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

inductive ReadRecipe (F R : Type) : Type → Type → Type 1 where
  | plain {A B} (p : Code F A B) : ReadRecipe F R A B
  | ref {A} (index : Code F A ℕ) : ReadRecipe F R A R
  | pair {A B C} (u : ReadRecipe F R A B) (v : ReadRecipe F R A C) : ReadRecipe F R A (B × C)
  | prepare {A B C} (p : Code F A B) (g : ReadRecipe F R B C) : ReadRecipe F R A C
  | branch {A B} (test : Code F A Bool) (yes no : ReadRecipe F R A B) : ReadRecipe F R A B
  | store {A B} (v : ReadRecipe F R A (Mem B)) (i : Code F A ℕ) (g : ReadRecipe F R A B) :
      ReadRecipe F R A (Mem B)
  | array {A B} (g : ReadRecipe F R (A × ℕ) B) : ReadRecipe F R A (Mem B)

namespace ReadRecipe

def run (r : Mem R) : {A B : Type} → ReadRecipe F R A B → A → B × ℕ
  | _,_,.plain p,x => p.run x
  | _,_,.ref i,x => let y := i.run x; (r y.1,y.2+1)
  | _,_,.pair g h,x =>
    let a := g.run r x
    let b := h.run r x
    ((a.1,b.1),a.2+b.2)
  | _,_,.prepare p g,x =>
    let a := p.run x
    let b := g.run r a.1
    (b.1,a.2+b.2)
  | _,_,.branch t g h,x =>
    let a := t.run x
    let b := if a.1 then g.run r x else h.run r x
    (b.1,a.2+1+b.2)
  | _,_,.store g i h,x =>
    let a := g.run r x
    let j := i.run x
    let b := h.run r x
    (NR53.store a.1 j.1 b.1,a.2+j.2+b.2+1)
  | _,_,.array g,x => (fun i => (g.run r (x,i)).1,1)

/-- Every suspended read, at every depth and every index, must fit the same reserve.
The result of a recipe can never be used as the backing data of a subrecipe. -/
def Safe (r : Mem R) (q : ℕ) : {A B : Type} → ReadRecipe F R A B → A → Prop
  | _,_,.plain _,_ => True
  | _,_,.ref _,_ => True
  | _,_,.pair g h,x => g.Safe r q x ∧ h.Safe r q x
  | _,_,.prepare p g,x => g.Safe r q (p.run x).1
  | _,_,.branch t g h,x => if (t.run x).1 then g.Safe r q x else h.Safe r q x
  | _,_,.store g _ h,x => g.Safe r q x ∧ h.Safe r q x
  | _,_,.array g,x => ∀ i : ℕ, (g.run r (x,i)).2 ≤ q ∧ g.Safe r q (x,i)

def Fits (p : ReadRecipe F R X Y) (r : Mem R) (q : ℕ) (x : X) :=
  (p.run r x).2 ≤ q ∧ p.Safe r q x

theorem Safe.mono {p : ReadRecipe F R X Y} {r : Mem R} {q u : ℕ} {x : X}
    (a : p.Safe r q x) (b : q ≤ u) : p.Safe r u x := by
  induction p with
  | plain | ref => trivial
  | pair _ _ f g | store _ _ _ f g => exact ⟨f a.1,g a.2⟩
  | prepare _ _ f => exact f a
  | branch t _ _ f g =>
    simp only [Safe] at a ⊢
    split
    next e => rw [ite_eq_left e] at a; exact f a
    next e => rw [ite_eq_right e] at a; exact g a
  | array _ f => exact fun i => ⟨(a i).1.trans b,f (a i).2⟩

theorem Fits.mono {p : ReadRecipe F R X Y} {r : Mem R} {q u : ℕ} {x : X}
    (a : p.Fits r q x) (b : q ≤ u) : p.Fits r u x :=
  ⟨a.1.trans b,a.2.mono b⟩

end ReadRecipe

end NR53
