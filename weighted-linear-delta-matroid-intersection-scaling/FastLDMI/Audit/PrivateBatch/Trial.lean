import FastLDMI.Audit.PrivateBatch.Session
import FastLDMI.Execution.Subcall.Trial

/-! # The same doubling and retry controls with the new response -/

namespace FastLDMI.Audit.PrivateBatch
open Subcalls Numeric Numeric.Dynamic
noncomputable section

variable {A B C O U V X I : Type} {n : ℕ}


open LDMI LDMI.Check Global Numeric.Machine Trial
variable (p : Program O (Session.Input A) (A × ℕ)) (d : Data (Fin n) I)

inductive Loop : A → Cap → A → List O → Tape → Prop
  | done {x q y g i l}
      (go : p (x,(header d q).value) (y,g) i l) (ok : (success g).value = true) :
      Loop x q y i (Trial.round d q l g)
  | more {x q v g i l} {u : Cap} {y j k}
      (go : p (x,(header d q).value) (v,g) i l) (yes : (success g).value = false)
      (shift : (change d q g).value = (u.root,u.odd)) (tail : Loop v u y j k) :
      Loop x q y (i ++ j) (Trial.round d q l g ++ retry d q g ++ k)

def trials : Program O A A := fun x y i l =>
  ∃ k, Loop p d x start y i k ∧ l = setup ++ k ++ endTape

variable {p d} {w : Session A U V X} {δ : O → ℕ} {x y z : A} {q : Cap}
  {i j : List O} {l k : Tape}

theorem Loop.single (h : Single p) (a : Loop p d x q y i l)
    (b : Loop p d x q z j k) : y = z ∧ i = j ∧ l = k := by
  induction a generalizing z j k with
  | done go stop =>
    cases b with
    | done e u =>
      obtain ⟨g,rfl,rfl⟩ := h go e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact ⟨rfl,rfl,rfl⟩
    | more e u =>
      obtain ⟨g,_⟩ := h go e
      obtain ⟨_,rfl⟩ := Prod.mk.inj g
      simp [stop] at u
  | more go yes move tail ih =>
    cases b with
    | done e u =>
      obtain ⟨g,_⟩ := h go e
      obtain ⟨_,rfl⟩ := Prod.mk.inj g
      simp [yes] at u
    | more e u shift t =>
      obtain ⟨g,rfl,rfl⟩ := h go e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      obtain rfl := cap_ext (move.symm.trans shift)
      obtain ⟨rfl,rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl,rfl⟩

theorem fewer (a : Aligned δ p w.run) (b : Trial.Loop w d x q y l) :
    ∃ j k, Loop p d x q y j k ∧ elapsed k + saved δ j = elapsed l := by
  induction b with
  | done go stop =>
    obtain ⟨i,k,h,t⟩ := a.forward go
    refine ⟨_,_,.done h stop,?_⟩
    rw [round_ticks,round_ticks,Nat.add_assoc,t]
  | more go yes move tail ih =>
    obtain ⟨i,k,h,t⟩ := a.forward go
    obtain ⟨j,r,b,g⟩ := ih
    refine ⟨_,_,.more h yes move b,?_⟩
    simp only [append,saved_append,round_ticks]
    omega

theorem restore (a : Aligned δ p w.run) (b : Loop p d x q y i l) :
    ∃ k, Trial.Loop w d x q y k ∧ elapsed l + saved δ i = elapsed k := by
  induction b with
  | done go stop =>
    obtain ⟨k,h,t⟩ := a.backward go
    refine ⟨_,.done h stop,?_⟩
    rw [round_ticks,round_ticks,Nat.add_assoc,t]
  | more go yes move tail ih =>
    obtain ⟨k,h,t⟩ := a.backward go
    obtain ⟨r,b,g⟩ := ih
    refine ⟨_,.more h yes move b,?_⟩
    simp only [append,saved_append,round_ticks]
    omega

theorem Aligned.repeated (a : Aligned δ p w.run) (d : Data (Fin n) I) :
    Aligned δ (trials p d) (Trial.run w d) := by
  constructor
  · rintro x y l ⟨l₀,b,rfl⟩
    obtain ⟨i,r,s,e⟩ := fewer a b
    refine ⟨i,_,⟨r,s,rfl⟩,?_⟩
    simp only [append]
    omega
  · rintro x y i k ⟨k₀,b,rfl⟩
    obtain ⟨r,s,e⟩ := restore a b
    refine ⟨_,⟨r,s,rfl⟩,?_⟩
    simp only [append]
    omega
  · rintro x y z i j l k ⟨l₀,u,t⟩ ⟨k₀,v,g⟩
    obtain ⟨rfl,rfl,rfl⟩ := Loop.single a.single u v
    exact ⟨rfl,rfl,t.trans g.symm⟩

/-- The staging call is itself part of the tape. -/
def staged (c : Pulse C) (f : C → Program O A B) : Program O A B :=
  fun x y i l => ∃ k, f c.val x y i k ∧ l = eval c ++ units [.store] ++ k

theorem stage (c : Pulse C) (f : C → Program O A B) {r : Routine A B}
    (a : Aligned δ (f c.val) r) : Aligned δ (staged c f) (load c r) := by
  constructor
  · rintro x y l ⟨l₀,b,rfl⟩
    obtain ⟨i,r,s,e⟩ := a.forward b
    exact ⟨i,_,⟨r,s,rfl⟩,by simp only [append]; omega⟩
  · rintro x y i k ⟨k₀,b,rfl⟩
    obtain ⟨r,s,e⟩ := a.backward b
    exact ⟨_,⟨r,s,rfl⟩,by simp only [append]; omega⟩
  · rintro x y z i j l k ⟨l₀,u,t⟩ ⟨k₀,v,g⟩
    obtain ⟨rfl,rfl,rfl⟩ := a.single u v
    exact ⟨rfl,rfl,t.trans g.symm⟩


end
end FastLDMI.Audit.PrivateBatch
