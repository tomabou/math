import GMP.Console.Law

/-!
# Reversible changes of tuple order and registry frames
-/

namespace GMP.Console

open GMP.Cost GMP.Panels GMP.Near.Fixed GMP.Queries

variable {V X Y Z W E : Type}

namespace Focus

def both (f : Focus V X) (g : Focus W Y) : Focus (V × W) (X × Y) where
  R := f.R × g.R
  split t := (((f.split t.1).1,(g.split t.2).1),(f.split t.1).2,(g.split t.2).2)
  join t := (f.join (t.1.1,t.2.1),g.join (t.1.2,t.2.2))
  split_ok :=
    .comp (.split f.split_ok g.split_ok)
      (show Move Bit (fun x : (f.R × X) × (g.R × Y) =>
        ((x.1.1,x.2.1),x.1.2,x.2.2)) from by certify_cost)
  join_ok :=
    .comp (show Move Bit (fun x : (f.R × g.R) × (X × Y) =>
      ((x.1.1,x.2.1),x.1.2,x.2.2)) from by certify_cost)
      (.split f.join_ok g.join_ok)
  restore v := by simp only [Prod.mk.eta,f.restore,g.restore]

def registry (f : Posts.System Y V) : Focus (Posts.State f) V :=
  (second _ _).trans ((second _ _).trans ((second _ _).trans
    ((second _ _).trans (second _ _))))

def posts (f : Posts.System Y V) (scope : Focus V X) :
    Focus (Posts.State f) X :=
  (registry f).trans scope

theorem contents {n k : ℕ} {f : Posts.System Y V} {π : Posts.Plan f n}
    {date : Posts.Date π} {u : Front (Fin n)} {s : Posts.State f} {a : Posts.ArrayOf Y}
    {φ : Equiv.Perm (Fin n)} {v : V} (scope : Focus V X)
    (h : Posts.Holds date u s v a φ k) :
    ((posts f scope).split s).2 = (scope.split v).2 := by
  have e : s.2.2.2.2.2 = v := congrArg (fun z => z.2.2) h.env_eq
  exact congrArg (fun x => (scope.split x).2) e

theorem active {n : ℕ} {f : Posts.System Y V} {π : Posts.Plan f n}
    {date : Posts.Date π} {u : Front (Fin n)} {s : Posts.State f}
    (scope : Focus V X) (h : Posts.Good date u s) :
    ∃ v, date.config v ∧ ((posts f scope).split s).2 = (scope.split v).2 := by
  obtain ⟨_,v,_,_,ok⟩ := h
  exact ⟨v,ok.env,scope.contents ok⟩

end Focus

end GMP.Console
