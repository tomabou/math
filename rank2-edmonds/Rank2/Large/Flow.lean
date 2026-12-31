import Rank2.Rules

/-! Continuation form of the existing instruction set. An address, a
list of chosen pivots, or a table shape may be known after tests. The
continuation has those static parameters, while the field-dependent
tables pass through the ordinary wires. Only the selected branch runs.
This is a syntax constructor, with no extra instruction or cost rule. -/
set_option autoImplicit false
namespace Rank2.Large

structure Flow (A B : Wire) (α : Type) where
  compile : ∀ {C W : Wire}, (α → Code (Both W B) C) → Code (Both W A) C

namespace Flow
open Run
variable {A B C : Wire} {α β : Type} {K : Type} [Field K] [DecidableEq K]

def ret (a : α) : Flow A A α := ⟨fun k => k a⟩

def bind (p : Flow A B α) (f : α → Flow B C β) : Flow A C β :=
  ⟨fun k => p.compile (fun a => (f a).compile k)⟩

def test (t : Code A Flag) (p q : Flow A B α) : Flow A B α :=
  ⟨fun k => .cond (.seq .snd t) (p.compile k) (q.compile k)⟩

def exec (p : Code A B) (a : α) : Flow A B α := ⟨fun k => .seq (.pair .fst (.seq .snd p)) (k a)⟩

def note (p : Code A B) (a : α) : Flow A A α :=
  ⟨fun k => .keep (.seq .snd p) (.seq .fst (k a))⟩

def keep (p : Flow A B α) : Flow A (Both A B) α :=
  ⟨fun k => .seq (.pair .arg .snd) (p.compile (fun a =>
    .seq (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)) (k a)))⟩

def finish (p : Flow A B α) : Code A B :=
  .seq (.pair .arg .arg) (p.compile (fun _ => .snd))

/-- Joint postcondition, universally quantified over the rest of the code. -/
def Holds (p : Flow A B α) (h : K → ℕ) (x : A K) (y : B K) (a : α) (w b : ℕ) :=
  ∀ ⦃C W : Wire⦄ (e : W K) (k : α → Code (Both W B) C) {u : C K} {w' b' : ℕ},
    Meets ((k a).run h (e,y)) u w' b' →
    Meets ((p.compile k).run h (e,x)) u (w+w') (max b b')

variable {h : K → ℕ} {x : A K} {y : B K} {z : C K} {a : α} {v : β}
  {w b w' b' : ℕ} {p q : Flow A B α}

theorem Holds.weaken (hp : Holds p h x y a w b) (hw : w ≤ w') (hb : b ≤ b') :
    Holds p h x y a w' b' :=
  fun _ _ e k _ _ _ hk => (hp e k hk).weaken (Nat.add_le_add_right hw _) (max_le_max_right _ hb)

theorem Holds.bind {f : α → Flow B C β}
    (hp : Holds p h x y a w b) (hf : Holds (f a) h y z v w' b') :
    Holds (p.bind f) h x z v (w+w') (max b b') := by
  intro D W e k u w₀ b₀ hk
  rw [Nat.add_assoc,max_assoc]
  exact hp e (fun a => (f a).compile k) (hf e k hk)

theorem ret_spec (a : α) (h : K → ℕ) (x : A K) : Holds (ret a) h x x a 0 0 := by
  intro D W e k u w₀ b₀ hk
  rw [Nat.zero_add,Nat.zero_max]
  exact hk

theorem exec_spec {r : Code A B} (hr : Meets (r.run h x) y w b) (a : α) :
    Holds (exec r a) h x y a w b := by
  intro D W e k u w₀ b₀ hk
  have hh : Meets ((Code.pair .fst (.seq .snd r)).run h (e,x)) (e,y) w b := by
    simpa [Code.run, Run.bind, Run.pure, Meets] using hr
  exact Code.seq_meets hh hk

theorem note_spec {r : Code A B} (hr : Meets (r.run h x) y w b) (a : α) :
    Holds (note r a) h x x a w b := by
  intro D W e k u w₀ b₀ hk
  have hh : Meets ((Code.seq .snd r).run h (e,x)) y w b := by
    simpa [Code.run, Run.bind, Run.pure, Meets] using hr
  apply Code.keep_meets hh
  have ht := Code.seq_meets
    (show Meets ((Code.fst : Code (Both (Both W A) B) (Both W A)).run h ((e,x),y)) (e,x) 0 0 from ⟨rfl,le_rfl,le_rfl⟩) hk
  rw [Nat.zero_add,Nat.zero_max] at ht
  exact ht

theorem test_spec {t : Code A Flag} {f : Bool} (ht : Meets (t.run h x) f w b)
    (hf : Holds (if f then p else q) h x y a w' b') :
    Holds (test t p q) h x y a (w+1+w') (max b b') := by
  intro D W e k u w₀ b₀ hk
  rw [Nat.add_assoc,Nat.add_assoc,max_assoc]
  have hh : Meets ((Code.seq .snd t).run h (e,x)) f w b := by
    simpa [Code.run, Run.bind, Run.pure, Meets] using ht
  apply Code.cond_meets hh
  cases f <;> exact hf e k hk

theorem test_yes {t : Code A Flag} (ht : Meets (t.run h x) true w b)
    (hf : Holds p h x y a w' b') :
    Holds (test t p q) h x y a (w+1+w') (max b b') :=
  test_spec ht hf

theorem test_no {t : Code A Flag} (ht : Meets (t.run h x) false w b)
    (hf : Holds q h x y a w' b') :
    Holds (test t p q) h x y a (w+1+w') (max b b') :=
  test_spec ht hf

theorem Holds.keep (hp : Holds p h x y a w b) :
    Holds p.keep h x (x,y) a w b := by
  intro D W e k u w₀ b₀ hk
  have hh := hp (W := Both W A) (e,x) (fun a =>
    .seq (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)) (k a))
    (w' := w₀) (b' := b₀) (u := u) (by simpa [Code.run, Run.bind, Run.pure, Meets] using hk)
  simpa only [Flow.keep, Code.run, Run.bind, Run.pure, Meets, Nat.zero_add,Nat.zero_max] using hh

theorem Holds.finish (hp : Holds p h x y a w b) :
    Meets (p.finish.run h x) y w b := by
  have ht := hp (W := A) x (fun _ => (Code.snd : Code (Both A B) B)) (u := y)
    (w' := 0) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩
  simpa only [Flow.finish,Code.run, Run.bind, Run.pure, Meets,Nat.zero_add,Nat.zero_max,
    Nat.add_zero,Nat.max_zero] using ht

end Flow
end Rank2.Large
