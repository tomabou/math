import FastLDMI.Execution.Subcall.Passes

/-!
# The exact finalization input of the widening loop

Record the path up to the last call. The path observes only the same
subroutine outputs and comparison results as the original loop.
-/

namespace FastLDMI.Audit.SheetLease.Growth
open Subcalls Pages
noncomputable section
set_option maxHeartbeats 46000

variable {A B C : Type} (w : Pages A B C) (R D : ℕ)

def enter : Tape := units [.load,.load,.load,.store,.store,.store,.jump]
def leave : Tape := units [.store]

/-- Each extension adds exactly the actual check tape and repeat branch. -/
inductive Path : B → ℕ → ℕ → B × ℕ × ℕ → Tape → Prop
  | done {y s p v q} (go : (w.walk R s y).val = (v,q))
      (stop : (decideNext R D p q).value = false) :
      Path y s p (v,s,p) (w.checkTape R D s p y ++ enter)
  | more {y s p v q z l} (go : (w.walk R s y).val = (v,q))
      (yes : (decideNext R D p q).value = true)
      (tail : Path v (increase R s).value q z l) :
      Path y s p z (w.checkTape R D s p y ++ again ++ l)

variable {w R D} {y : B} {s p : ℕ} {z z' : B × ℕ × ℕ} {x : C} {l k : Tape}

theorem Path.fixed (d : Path w R D y s p z l) (e : Path w R D y s p z' k) :
    z = z' ∧ l = k := by
  induction d generalizing z' k with
  | done a b =>
    cases e with
    | done a' =>
      obtain ⟨rfl,rfl⟩ := agree (a.symm.trans a')
      exact ⟨rfl,rfl⟩
    | more a' b' =>
      obtain ⟨rfl,rfl⟩ := agree (a.symm.trans a')
      simp [b] at b'
  | more a b _ ih =>
    cases e with
    | done a' b' =>
      obtain ⟨rfl,rfl⟩ := agree (a.symm.trans a')
      simp [b] at b'
    | more a' _ g =>
      obtain ⟨rfl,rfl⟩ := agree (a.symm.trans a')
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem Path.closed (d : Path w R D y s p z l) :
    Pass w R D y s p (w.finish z).val (l ++ eval (w.finish z) ++ leave) := by
  induction d with
  | done a b =>
    simpa only [commitTape,flush,enter,leave,List.append_assoc] using Pass.done a b
  | more a b _ ih =>
    simpa only [List.append_assoc] using Pass.more a b ih

theorem split (d : Pass w R D y s p x l) :
    ∃ z f, Path w R D y s p z f ∧ x = (w.finish z).val ∧
        l = f ++ eval (w.finish z) ++ leave := by
  induction d with
  | done a b =>
    exact ⟨_,_,.done a b,rfl,by simp only [commitTape,flush,enter,leave,List.append_assoc]⟩
  | more a b _ ih =>
    obtain ⟨_,_,u,rfl,rfl⟩ := ih
    exact ⟨_,_,.more a b u,rfl,by simp only [List.append_assoc]⟩

def Prefix (w : Pages A B C) (R D : ℕ) (a : A × ℕ) (z : B × ℕ × ℕ) (l : Tape) :=
  ∃ t, Path w R D (w.boot a).val.1 (width a.2).value (w.boot a).val.2 z t ∧
    l = w.openTape a ++ t

variable {a : A × ℕ}

theorem Prefix.fixed (d : Prefix w R D a z l) (e : Prefix w R D a z' k) :
    z = z' ∧ l = k := by
  obtain ⟨_,u,rfl⟩ := d
  obtain ⟨_,v,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := u.fixed v
  exact ⟨rfl,rfl⟩

theorem Prefix.closed (d : Prefix w R D a z l) :
    w.run R D a (w.finish z).val (l ++ eval (w.finish z) ++ leave) := by
  obtain ⟨_,u,rfl⟩ := d
  exact ⟨_,u.closed,by simp only [List.append_assoc]⟩

theorem split_run (d : w.run R D a x l) :
    ∃ z f, Prefix w R D a z f ∧ x = (w.finish z).val ∧
        l = f ++ eval (w.finish z) ++ leave := by
  obtain ⟨_,r,rfl⟩ := d
  obtain ⟨_,_,u,rfl,rfl⟩ := split r
  exact ⟨_,_,⟨_,u,rfl⟩,rfl,by simp only [List.append_assoc]⟩

end
end FastLDMI.Audit.SheetLease.Growth
