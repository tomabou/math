import FastLDMI.Window.Normalize

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {a b : Option V} {m n : ℕ} {f : V → K} {c : K}
  {d : V → ℕ} {P : Finset V} {r : ℕ → ℕ} {q : Option V → ℕ}

structure Reorder (s : State V K) (r : ℕ → ℕ) (q : Option V → ℕ) : Prop where
  mono : StrictMono r
  zero : r 0 = 0
  live : ∀ a, s.known a ↔ 0 < q a
  normal : ∀ a, ¬ extra s a → q a = r (s.rank a)
  insert : ∀ a, extra s a → q a < r (s.rank a)
  before : ∀ i j, 0 < s.stamp i → extra s (some j) → s.tag j = s.tag i →
    q (some j) < r (s.stamp i)

def Extras (s : State V K) (q : Option V → ℕ) (n : ℕ)
    (x : V → Option V → K) (P : Finset V) (u : V × Option V) :=
  inZone q n x P u ∧ extra s u.2

namespace Reorder
variable (w : Reorder s r q) (h : s.Closed M)
include w

omit [Fintype V] [DecidableEq V] in
theorem le (a : Option V) : q a ≤ r (s.rank a) := by
  by_cases e : extra s a
  · exact (w.insert _ e).le
  exact (w.normal _ e).le

omit [Fintype V] [DecidableEq V] in
theorem place (t : Present s.rank n a) : Present q (r n) a :=
  ⟨(w.live _).mp t.1,(w.le _).trans (w.mono.monotone t.2)⟩

include h

theorem shift (t : 0 < s.stamp i) (f : V → K) (c : K)
    (ne : provisional s c f (some i) ≠ permanent s D c f (some i)) :
    ∃ j, extra s (some j) ∧ permanent s D c f (some j) ≠ 0 ∧ q (some j) < r (s.stamp i) := by
  have e : s.coeff i * permanent s D c f (some (s.side i)) ≠ 0 := by
    intro z; exact ne (by rw [recurrence h.valid t,z,sub_zero])
  have a := term h.valid t e
  exact ⟨_,a.1,a.2,w.before i _ t a.1 (h.valid.local_col t)⟩

theorem send (v : Touch s.rank n (provisional s c f) a) :
    (Touch q (r n) (permanent s D c f) a ∧ r (s.rank a) = q a) ∨
    ∃ j, Touch q (r n) (permanent s D c f) j ∧ extra s j ∧ q j < r (s.rank a) := by
  have l := w.place v.1
  by_cases eq : provisional s c f a = permanent s D c f a
  · have z := ne_of_eq_of_ne eq.symm v.2
    by_cases p : extra s a
    · exact .inr ⟨_,⟨l,z⟩,p,w.insert _ p⟩
    exact .inl ⟨⟨l,z⟩,(w.normal _ p).symm⟩
  cases a with
  | none => exact (eq rfl).elim
  | some i =>
    obtain ⟨j,u,a,t⟩ := w.shift h v.1.1 f c eq
    have b := (inserted h u).2.1
    exact .inr ⟨some j,⟨⟨(w.live _).mp b,t.le.trans (w.mono.monotone v.1.2)⟩,a⟩,u,t⟩

end Reorder

end
end FastLDMI.Gliding
