import FastLDMI.Invocation.Resolver

/-! # Finite observations of partial returns -/

open LDMI
namespace FastLDMI.Invocation
noncomputable section

open Scaling
variable {A B : Type} {p : Task A B} {x : A} {H : ℕ}

/-- A denotation agrees with finite procedure execution *in both
directions* at all durations observable up to H. -/
def Adequate (f : Resolver) (H : ℕ) : Prop :=
  ∀ {A B : Type} (p : Task A B) (d : p.Deterministic) (x : A)
    (b y : B) (t : ℕ), t ≤ H →
    ((f.execute p d x b).val = y ∧ (f.execute p d x b).time = t ↔
      ∃ n : ℕ, p x y n ∧ t = 1+n)

/-- This is a proof about extending the graph of a partial operation
beyond an observation bound. The extension and H are not operations or
input parameters of the program. -/
theorem adequate_exists (H : ℕ) : ∃ f : Resolver, Adequate f H := by
  classical
  let extend : ∀ {A B : Type} (p : Task A B), p.Deterministic → A → B → Pulse B :=
    fun {_ _} p d x b =>
      if ∃ y n, p x y n then standard.execute p d x b else Pulse.invoke ⟨b,H⟩
  have agree {A B : Type} {p : Task A B} {x : A} {y : B} {n : ℕ}
      (d : p.Deterministic) (b : B) (e : p x y n) :
      (extend p d x b).val = y ∧ (extend p d x b).time = 1+n := by
    have ok : ∃ u k, p x u k := ⟨y,n,e⟩
    dsimp only [extend]
    rw [if_pos ok]
    exact standard.agrees (p:=p) (x:=x) d b e
  let f : Resolver := ⟨extend,agree⟩
  refine ⟨f,?_⟩
  intro A B p d x b y t ht
  constructor
  · rintro ⟨r,u⟩
    by_cases done : ∃ y n, p x y n
    · obtain ⟨v,n,e⟩ := done
      obtain ⟨g,w⟩ := f.agrees (p:=p) (x:=x) d b e
      exact ⟨n,(g.symm.trans r) ▸ e,u.symm.trans w⟩
    · change (extend p d x b).time = t at u
      dsimp only [extend] at u
      rw [if_neg done,Pulse.invoke_time] at u
      change 1+H = t at u
      omega
  · rintro ⟨n,e,rfl⟩
    exact f.agrees (p:=p) (x:=x) d b e

theorem Adequate.finite {f : Resolver} (u : Adequate f H) (d : p.Deterministic)
    (b : B) (h : (f.execute p d x b).time ≤ H) :
    ∃ n, p x (f.execute p d x b).val n ∧ (f.execute p d x b).time = 1+n :=
  (u p d x b _ _ h).mp ⟨rfl,rfl⟩

theorem Adequate.agree {f : Resolver} (u : Adequate f H) (g : Resolver)
    (d : p.Deterministic) (a b : B) (h : (f.execute p d x a).time ≤ H) :
    f.execute p d x a = g.execute p d x b := by
  obtain ⟨_,e,_⟩ := u.finite (p:=p) (x:=x) d a h
  exact forced (p:=p) (x:=x) f g d e a b

end
end FastLDMI.Invocation
