import FastLDMI.Pulse.Task

/-! # Elimination of the totalization in a paid subroutine call -/

namespace FastLDMI.Audit.Calls
open Scaling
noncomputable section
set_option maxHeartbeats 200000


variable {A B C : Type} {p : Task A B} {x : A} {y : B} {n a : ℕ}
    {k : B → C × ℕ} {r : Pulse C}

/-- An immediate return, with no additional instruction. -/
def pass (b : B) : B × ℕ := (b,0)

/-- Executing a bound continuation includes the binding charge. -/
def follow (f : B → Pulse C) (y : B) : C × ℕ := ((f y).val,1 + (f y).time)

/-- A relational version of the caller on one legal input. The prefix
cost `a` stops just before dispatch. The same subroutine run provides
the input of the continuation and all the cost between prefix and suffix. -/
def Run (p : Task A B) (x : A) (a : ℕ) (k : B → C × ℕ) (z : C) (t : ℕ) : Prop :=
  ∃ y n, p x y n ∧ (k y).1 = z ∧ a + 1 + n + (k y).2 = t

/-- The actual pulse and the semantics with no default argument coincide.
In addition to the equation, require an execution and global determinism. -/
structure Linked (p : Task A B) (x : A) (a : ℕ) (k : B → C × ℕ) (r : Pulse C) : Prop where
  det : p.Deterministic
  paid : ∃ y n, p x y n
  trace : ∀ y n, p x y n → r.val = (k y).1 ∧ r.time = a + 1 + n + (k y).2

theorem Linked.iff (h : Linked p x a k r) (z : C) (t : ℕ) :
    r.val = z ∧ r.time = t ↔ Run p x a k z t := by
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨y,n,e⟩ := h.paid
    exact ⟨y,n,e,(h.trace y n e).1.symm,(h.trace y n e).2.symm⟩
  · rintro ⟨y,n,e,rfl,rfl⟩
    exact h.trace y n e

theorem Linked.runs (h : Linked p x a k r) : Run p x a k r.val r.time :=
  (h.iff _ _).mp ⟨rfl,rfl⟩

/-- Replace a caller specification by a single execution of its subroutine.
The output predicate and the time bound are checked on the same witness. -/
theorem Linked.ensures (h : Linked p x a k r) (F : C → Prop) (b : ℕ) :
    r.Ensures F b ↔
      ∃ y n, p x y n ∧ F (k y).1 ∧ a + 1 + n + (k y).2 ≤ b := by
  unfold Pulse.Ensures
  constructor
  · obtain ⟨y,n,e⟩ := h.paid
    obtain ⟨i,j⟩ := h.trace y n e
    rw [i,j]
    exact fun ⟨f,g⟩ => ⟨y,n,e,f,g⟩
  · rintro ⟨y,n,e,f,g⟩
    obtain ⟨i,j⟩ := h.trace y n e
    rw [i,j]
    exact ⟨f,g⟩

/-- At a direct or tail call, the procedure itself supplies the observed
value and time once the prefix and dispatch are deducted. -/
theorem Linked.returned {s : Pulse B} (h : Linked p x a pass s) :
    a + 1 ≤ s.time ∧ p x s.val (s.time - (a + 1)) := by
  obtain ⟨y,n,e⟩ := h.paid
  obtain ⟨i,j⟩ := h.trace y n e
  simp only [pass, Nat.add_zero] at i j
  rw [i,j,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,e⟩

private theorem same {u v : Pulse B} (x : u.val = v.val) (y : u.time = v.time) : u = v := by
  cases u
  cases v
  congr

/-- The default argument can be changed arbitrarily. More strongly, the
function of that argument is equal to invoking the unique paid result. -/
theorem Linked.erase (h : Linked p x a k r) :
    ∃! w : B × ℕ, p x w.1 w.2 ∧
      ∀ fallback : B, Pulse.call p h.det x fallback = Pulse.invoke ⟨w.1,w.2⟩ := by
  obtain ⟨y,n,e⟩ := h.paid
  refine ⟨(y,n),⟨e,fun b => ?_⟩,fun w d => ?_⟩
  · obtain ⟨i,j⟩ := Pulse.call_run (p:=p) (x:=x) h.det b e
    exact same i j
  · obtain ⟨i,j⟩ := h.det d.1 e
    exact Prod.ext i j

theorem Linked.fallback (h : Linked p x a k r) (v w : B) :
    Pulse.call p h.det x v = Pulse.call p h.det x w := by
  obtain ⟨_,⟨_,t⟩,_⟩ := h.erase
  exact (t v).trans (t w).symm

/-- A previously proven budgeted execution also supplies an unbounded witness. -/
theorem paid_of_under (e : p.Under x y n) : ∃ b t, p x b t := by
  obtain ⟨t,h,_⟩ := e
  exact ⟨_,_,h⟩

theorem Linked.before (d : p.Deterministic) (b : B) (e : ∃ y n, p x y n)
    {u : Pulse B} (v : u.val = (Pulse.call p d x b).val)
    (t : u.time = a + (Pulse.call p d x b).time) :
    Linked p x a pass u := by
  refine ⟨d,e,fun y n g => ?_⟩
  obtain ⟨i,j⟩ := Pulse.call_run (p:=p) (x:=x) d b g
  exact ⟨v.trans i,by rw [t,j]; simp [pass,add_assoc]⟩

theorem Linked.direct (d : p.Deterministic) (b : B) (e : ∃ y n, p x y n) :
    Linked p x 0 pass (Pulse.call p d x b) :=
  Linked.before (p:=p) (x:=x) d b e rfl (Nat.zero_add _).symm

theorem Linked.through (d : p.Deterministic) (b : B) (e : ∃ y n, p x y n)
    (f : B → Pulse C) (v : r.val = (f (Pulse.call p d x b).val).val)
    (t : r.time = a + (Pulse.call p d x b).time + 1 + (f (Pulse.call p d x b).val).time) :
    Linked p x a (follow f) r := by
  refine ⟨d,e,fun y n g => ?_⟩
  obtain ⟨i,j⟩ := Pulse.call_run (p:=p) (x:=x) d b g
  rw [v,t,i,j]
  exact ⟨rfl,by simp [follow,add_assoc]⟩

end
end FastLDMI.Audit.Calls
