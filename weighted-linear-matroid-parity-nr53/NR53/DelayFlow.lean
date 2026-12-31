import NR53.DelayRecipe

/-! Structured programs with read reserves. A persistent view first makes strict copies. A local view can use the current input but only a copied scalar output can escape. The reserve is a runtime input and every generated lookup must be proved to fit it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

structure Episode (Y : Type) where
  val : Y
  ticks : ℕ
  extra : ℕ
  valid : Prop

abbrev LocalInput (X : Type) := X × ℕ × ℕ
abbrev Backing (X R : Type) := (X × Mem R) × R × ℕ × ℕ

def borrow (a : Backing X R) : Mem R :=
  fun i => if i < a.2.2.1 then a.1.2 i else a.2.1

def copyToll (q n : ℕ) := 1+1+n*(q+1+2)

def newTable (s : Scope.Seal F X) (g : ReadRecipe F R (X × ℕ) Y)
    (q : ℕ) (a : Backing X R) : Episode (Mem Y) :=
  let n := a.2.2.1
  let b := a.2.2.2
  let x := s.copy n a.1.1
  let r := borrow a
  ⟨fun i => (g.run r (x,i)).1,
    s.bill (1+q) n+copyToll (1+q) n+4,max q b,∀ i, g.Fits r b (x,i)⟩

def localTable (g : ReadRecipe F Unit (X × ℕ) Y) (s : Scope.Seal F Z)
    (p : Code F (X × Mem Y) Z) (q : ℕ) (a : LocalInput X) : Episode Z :=
  let k := (1+q)*(1+a.2.2)
  let r : Mem Unit := fun _ => ()
  let b := p.metered k (a.1,fun i => (g.run r (a.1,i)).1)
  ⟨s.copy a.2.1 b.1,b.2+s.bill k a.2.1+4,q,∀ i, g.Fits r a.2.2 (a.1,i)⟩

inductive Flow (F : Type) : Type → Type → Type 1 where
  | core {A B} (p : Code F A B) : Flow F A B
  | seq {A B C} (p : Flow F A B) (u : Flow F B C) : Flow F A C
  | pair {A B C} (p : Flow F A B) (u : Flow F A C) : Flow F A (B × C)
  | branch {A B} (test : Flow F A Bool) (yes no : Flow F A B) : Flow F A B
  | loop {A S} (body : Flow F ((A × ℕ) × S) S) : Flow F ((A × ℕ) × S) S
  | install {A B H} (s : Scope.Seal F A) (g : ReadRecipe F H (A × ℕ) B) :
      Flow F (Backing A H) (Mem B)
  | inside {A B C} (g : ReadRecipe F Unit (A × ℕ) B) (s : Scope.Seal F C)
      (p : Code F (A × Mem B) C) : Flow F (LocalInput A) C

namespace Flow

def steps (step : ℕ → (X × ℕ) × S → Episode S) (q : ℕ) (x : X) (s : S) :
    ℕ → Episode S
  | 0 => ⟨s,1,q,True⟩
  | n+1 =>
    let p := steps step q x s n
    let t := step p.extra ((x,n),p.val)
    ⟨t.val,p.ticks+t.ticks+2,t.extra,p.valid ∧ t.valid⟩

def run : {A B : Type} → Flow F A B → ℕ → A → Episode B
  | _,_,.core p,q,x =>
    let s := p.metered (1+q) x
    ⟨s.1,s.2,q,True⟩
  | _,_,.seq p u,q,x =>
    let s := p.run q x
    let t := u.run s.extra s.val
    ⟨t.val,s.ticks+t.ticks,t.extra,s.valid ∧ t.valid⟩
  | _,_,.pair p u,q,x =>
    let s := p.run q x
    let t := u.run s.extra x
    ⟨(s.val,t.val),s.ticks+t.ticks,t.extra,s.valid ∧ t.valid⟩
  | _,_,.branch test yes no,q,x =>
    let s := test.run q x
    let t := if s.val then yes.run s.extra x else no.run s.extra x
    ⟨t.val,s.ticks+1+t.ticks,t.extra,s.valid ∧ t.valid⟩
  | _,_,.loop p,q,x => steps p.run q x.1.1 x.2 x.1.2
  | _,_,.install s g,q,x => newTable s g q x
  | _,_,.inside g s p,q,x => localTable g s p q x

def Returns (p : Flow F X Y) (x : X) (y : Y) (t : ℕ) : Prop :=
  (p.run 0 x).valid ∧ (p.run 0 x).val = y ∧ (p.run 0 x).ticks = t

theorem unique {p : Flow F X Y} {x : X} {y z : Y} {t u : ℕ}
    (h : p.Returns x y t) (l : p.Returns x z u) : y = z ∧ t = u :=
  ⟨h.2.1.symm.trans l.2.1,h.2.2.symm.trans l.2.2⟩

end Flow

end NR53
