import GMP.Console.Gather

/-!
# Borrowing a component of a larger registry

Only structural moves may split and restore the state.  A checked
routine on the borrowed component has the same cost inside the
larger register, without copying the untouched arrays.
-/

namespace GMP.Console

open GMP.Cost GMP.Panels GMP.Near.Fixed GMP.Queries

variable {V X Y Z W E : Type}

structure Focus (V X : Type) where
  R : Type
  split : V → R × X
  join : R × X → V
  split_ok : Move Bit split
  join_ok : Move Bit join
  restore : ∀ v, join (split v) = v

namespace Focus

variable (f : Focus V X)

def lift (p : Posts.Local X Y Z) : Posts.Local V Y Z where
  run t :=
    let w := Cost.frame p.run ((f.split t.1).1,(f.split t.1).2,t.2)
    ((f.join (w.1.1,w.1.2.1),w.1.2.2),w.2)
  checked :=
    .input (.comp (.split f.split_ok .arg) .assoc)
      (.output (.frame p.checked) (.comp .unassoc (.split f.join_ok .arg)))

theorem reads {p : Posts.Local X Y Z} {v : V} {u : Y} {x : X} {z : Z} {d : ℕ}
    (at_x : (f.split v).2 = x) (ok : Posts.Reads p x u z d) :
    Posts.Reads (f.lift p) v u z d := by
  subst x
  simp only [Posts.Reads,lift,frame,ok.1,Prod.mk.eta,f.restore]
  exact ⟨True.intro,ok.2⟩

def trans (g : Focus X Y) : Focus V Y where
  R := f.R × g.R
  split v := (((f.split v).1,(g.split (f.split v).2).1),(g.split (f.split v).2).2)
  join z := f.join (z.1.1,g.join (z.1.2,z.2))
  split_ok := .comp f.split_ok (.comp (.split .arg g.split_ok) .unassoc)
  join_ok := .comp (.comp .assoc (.split .arg g.join_ok)) f.join_ok
  restore v := by simp only [Prod.mk.eta,g.restore,f.restore]

def second (V X : Type) : Focus (V × X) X :=
  ⟨V,id,id,.arg,.arg,fun _ => rfl⟩

def first (V X : Type) : Focus (V × X) V :=
  ⟨X,Prod.swap,Prod.swap,.swap,.swap,fun _ => rfl⟩

end Focus

end GMP.Console
