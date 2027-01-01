import FastLDMI.Pulse.Core

/-!
# Compositional reasoning about the same metered execution

A judgment always mentions its program. The conjunction records the
postcondition of that program and a bound on its own time.
-/
namespace FastLDMI.Pulse
variable {A B : Type} {p : Pulse A} {q : A → Pulse B} {x : A}
  {F : A → Prop} {G : B → Prop} {n m u : ℕ}

def Ensures (p : Pulse A) (F : A → Prop) (n : ℕ) := F p.val ∧ p.time ≤ n

theorem Ensures.mono (a : p.Ensures F n) (h : n ≤ m) : p.Ensures F m :=
  ⟨a.1,a.2.trans h⟩

theorem Ensures.post {W : A → Prop} (a : p.Ensures F n) (h : ∀ x, F x → W x) :
    p.Ensures W n := ⟨h _ a.1,a.2⟩

theorem Ensures.then_do (a : p.Ensures F n) (z : ∀ x, F x → (q x).Ensures G m) :
    (p >>= q).Ensures G (n+1+m) :=
  ⟨(z _ a.1).1,Nat.add_le_add (Nat.add_le_add_right a.2 _) (z _ a.1).2⟩

theorem Ensures.then_le (a : p.Ensures F n) (h : n+1+m ≤ u)
    (z : ∀ x, F x → (q x).Ensures G m) : (p >>= q).Ensures G u :=
  (a.then_do z).mono h

theorem fixed (e : p.val = x) (h : p.time ≤ n) (z : (q x).Ensures G m) :
    (p >>= q).Ensures G (n+1+m) := by
  subst x; exact ⟨z.1,Nat.add_le_add (Nat.add_le_add_right h _) z.2⟩

theorem local_read (z : (q x).Ensures G m) :
    (ref x >>= q).Ensures G (2+m) := fixed rfl le_rfl z

theorem after_time (t : p.time ≤ n) (z : (q p.val).Ensures G m) :
    (p >>= q).Ensures G (n+1+m) := fixed rfl t z

theorem after_le (t : p.time ≤ n) (h : n+1+m ≤ u) (z : (q p.val).Ensures G m) :
    (p >>= q).Ensures G u := (after_time t z).mono h

end FastLDMI.Pulse
