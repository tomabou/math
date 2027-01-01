import FastLDMI.Audit.Calls.Receipt

/-! # Interpreting finite desk calls in the view builder

A flow pairs the existing total denotation with a partial execution
relation. The latter evaluates the right-hand side of a bind on the
actual return from the left. Its call rule requires a derivation of the
invoked task, and has no alternative rule for an absent derivation.
The `agrees` proof checks both the return and the exact clock.
-/
namespace FastLDMI.Gate.View
open Scaling
noncomputable section

structure Flow (A : Type) where
  old : Pulse A
  run : A → ℕ → Prop
  agrees : ∀ {v t}, run v t → old.val = v ∧ old.time = t

namespace Flow
variable {A B : Type}

def Live (p : Flow A) : Prop := ∃ v t, p.run v t

theorem Live.actual {p : Flow A} (a : p.Live) : p.run p.old.val p.old.time := by
  obtain ⟨v,t,r⟩ := a
  obtain ⟨w,z⟩ := p.agrees r
  rwa [w,z]

def atom (p : Pulse A) : Flow A where
  old := p
  run x t := p.val = x ∧ p.time = t
  agrees r := r

theorem atom_live (p : Pulse A) : (atom p).Live := ⟨_,_,rfl,rfl⟩

def send (p : Task A B) (d : p.Deterministic) (x : A) (fallback : B) : Pulse B :=
  Pulse.call p d x fallback

theorem send_paid (p : Task A B) (d : p.Deterministic) (x : A) (fallback : B)
    (u : ∃ b t, p x b t) :
    Audit.Calls.Linked p x 0 Audit.Calls.pass (send p d x fallback) := by
  refine ⟨d,u,?_⟩
  intro y k r
  have a := Pulse.call_run (p:=p) (x:=x) d fallback r
  exact ⟨a.1,a.2⟩

def query (p : Task A B) (d : p.Deterministic) (x : A) (fallback : B) : Flow B where
  old := send p d x fallback
  run y t := ∃ k, p x y k ∧ t = 1+k
  agrees := by
    rintro y _ ⟨k,r,rfl⟩
    exact (send_paid p d x fallback ⟨y,k,r⟩).trace y k r

theorem query_live {p : Task A B} {d : p.Deterministic} {x : A} {fallback : B}
    {v : B} {k : ℕ} (r : p x v k) : (query p d x fallback).Live :=
  ⟨v,1+k,k,r,rfl⟩

def link (p : Flow A) (k : A → Flow B) : Flow B where
  old := p.old >>= fun x => (k x).old
  run y t := ∃ x i j, p.run x i ∧ (k x).run y j ∧ t = i+1+j
  agrees := by
    rintro y _ ⟨x,i,j,r,s,rfl⟩
    obtain ⟨e,f⟩ := p.agrees r
    obtain ⟨a,b⟩ := (k x).agrees s
    simp only [Pulse.bind_val,Pulse.bind_time,e,f,a,b,and_self]

instance : Bind Flow := ⟨link⟩

theorem live_bind (p : Flow A) (k : A → Flow B) :
    (p >>= k).Live ↔ p.Live ∧ (k p.old.val).Live := by
  constructor
  · rintro ⟨y,t,x,i,j,r,s,_⟩
    rw [(p.agrees r).1]
    exact ⟨⟨x,i,r⟩,y,j,s⟩
  · rintro ⟨a,y,j,s⟩
    exact ⟨y,_,_,_,j,a.actual,s,rfl⟩

theorem live_atom (p : Pulse A) (k : A → Flow B) :
    (atom p >>= k).Live ↔ (k p.val).Live :=
  (live_bind _ _).trans (and_iff_right (atom_live p))

def test (b : Bool) (l r : Unit → Flow A) : Flow A where
  old := Pulse.test b (fun u => (l u).old) (fun u => (r u).old)
  run v t := ∃ k, (if b then l () else r ()).run v k ∧ t = 2+k
  agrees := by
    rintro v _ ⟨k,q,rfl⟩
    cases b
    · obtain ⟨e,f⟩ := (r ()).agrees q
      exact ⟨e,congrArg (2+·) f⟩
    · obtain ⟨e,f⟩ := (l ()).agrees q
      exact ⟨e,congrArg (2+·) f⟩

theorem live_test (b : Bool) (l r : Unit → Flow A) :
    (test b l r).Live ↔ (if b then l () else r ()).Live := by
  constructor
  · rintro ⟨v,t,k,q,_⟩
    exact ⟨v,k,q⟩
  · rintro ⟨v,k,q⟩
    exact ⟨v,2+k,k,q,rfl⟩

def inspect (l : List A) (nil : Unit → Flow B) (cons : A → List A → Flow B) : Flow B where
  old := Pulse.inspect l (fun u => (nil u).old) (fun i t => (cons i t).old)
  run v t := match l with
    | [] => ∃ k, (nil ()).run v k ∧ t = 2+k
    | i::is => ∃ k, (cons i is).run v k ∧ t = 4+k
  agrees := by
    intro v t q
    cases l with
    | nil =>
      obtain ⟨k,r,rfl⟩ := q
      obtain ⟨e,f⟩ := (nil ()).agrees r
      exact ⟨e,congrArg (2+·) f⟩
    | cons i is =>
      obtain ⟨k,r,rfl⟩ := q
      obtain ⟨e,f⟩ := (cons i is).agrees r
      exact ⟨e,congrArg (4+·) f⟩

theorem inspect_nil {nil : Unit → Flow B} {cons : A → List A → Flow B}
    (s : (nil ()).Live) : (inspect [] nil cons).Live := by
  obtain ⟨v,k,w⟩ := s
  exact ⟨v,2+k,k,w,rfl⟩

theorem inspect_cons {nil : Unit → Flow B} {cons : A → List A → Flow B}
    {i : A} {l : List A} (s : (cons i l).Live) : (inspect (i::l) nil cons).Live := by
  obtain ⟨v,k,w⟩ := s
  exact ⟨v,4+k,k,w,rfl⟩

end Flow
end
end FastLDMI.Gate.View
