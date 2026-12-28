import GMP.Four.Cuts

/-!
# Colors of support sets

Only the function on one fixed level is used. A nonempty
monochromatic support passes its color on to the next position.
For the two heads, either their supports agree or every member
of their union has the same color.
-/

namespace GMP.Four

variable {A C : Type} {s t p q : A → Prop} {c d : C} {b : Option C}

def Has (s : A → Prop) := ∃ a, s a
def Mono (f : A → C) (s : A → Prop) (c : C) := ∀ a, s a → f a = c

structure Palette (A C : Type) where
  level : A → ℕ
  color : A → C
  name : ℕ → (A → Prop) → C
  mono : ∀ {s : A → Prop} {c : C} {i : ℕ}, Has s → Mono color s c → name i s = c

def allow (b : Option C) (c : C) := b ≠ some c

theorem allows (c : C) : allow none c := by simp [allow]
theorem allowed {d : C} (ne : c ≠ d) : allow (some d) c := by
  simpa [allow] using Ne.symm ne

theorem only (h : ¬ allow b c) : b = some c := not_not.mp h

variable {a : Palette A C} {i : ℕ}

structure Heads (a : Palette A C) (i : ℕ) (s t : A → Prop) (c : C) : Prop where
  both : ∃ x, s x ∧ t x
  left : a.name i s = c
  right : a.name i t = c
  shared : s = t ∨ Mono a.color s c ∧ Mono a.color t c

namespace Heads

theorem flip (h : Heads a i s t c) : Heads a i t s c :=
  ⟨let ⟨x,f,g⟩ := h.both; ⟨x,g,f⟩,h.right,h.left,h.shared.imp Eq.symm And.symm⟩

theorem common (h : Heads a i s t c) (m : ∀ x, s x → t x → a.color x = d) :
    c = d := by
  obtain ⟨x,f,g⟩ := h.both
  rcases h.shared with rfl|z
  · exact h.left.symm.trans (a.mono ⟨x,f⟩ (fun j q => m j q q))
  exact (z.1 _ f).symm.trans (m _ f g)

theorem pick (h : Heads a i s t c) (a0 : allow b c) : ∃ x, s x ∧ t x ∧ allow b (a.color x) := by
  by_contra! bad
  obtain ⟨x,f,g⟩ := h.both
  have e := only (bad x f g)
  have eq := h.common (d := a.color x) fun j u v => Option.some.inj ((only (bad j u v)).symm.trans e)
  exact a0 (e.trans (congrArg some eq.symm))

theorem match_colors (h : Heads a i s t c) (k : Heads a i p q d)
    (x : ∀ z, s z → t z → p z) (y : ∀ z, p z → q z → t z) : c = d := by
  rcases k.shared with e|m
  · rcases h.shared with w|l
    · have same : s = p := by
        funext r
        apply propext
        rw [w]
        exact ⟨fun hr => x r (w.symm ▸ hr) hr,fun hr => y r hr (e ▸ hr)⟩
      exact h.left.symm.trans ((congrArg (a.name i) same).trans k.left)
    · exact (k.common fun z f g => l.2 z (y z f g)).symm
  · exact h.common fun z f g => m.1 z (x z f g)

end Heads

theorem some_visible (a : Palette A C) (i : ℕ) (h : Has s) (ok : allow b (a.name i s)) :
    ∃ x, s x ∧ allow b (a.color x) := by
  by_contra! bad
  obtain ⟨x,u⟩ := h
  have eq := only (bad x u)
  have m : Mono a.color s (a.color x) :=
    fun z w => Option.some.inj ((only (bad z w)).symm.trans eq)
  exact ok (eq.trans (congrArg some (a.mono (i := i) ⟨x,u⟩ m).symm))

end GMP.Four
