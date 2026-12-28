import GMP.Locality.Agreement

/-!
# Composing finite sets of observed positions

For a bind use the union of the positions from its two executions.
For a branch only the test and the chosen arm contribute.
-/

namespace GMP.Execution.Locality

open Ownership Ownership.Layout ScalarTrace

variable {F W X Y Z : Type} {all : Visible F}
  {a : Layout F X} {b : Layout F Y} {c : Layout F Z} {d : Layout F W}
  {p : X → Log Y}

theorem Observed.implies (h : Observed all a p) (b : Layout F Y) :
    Supported all a b p := by
  intro x
  obtain ⟨s,sz,ok⟩ := h x
  refine ⟨s,sz,fun t inc y r => ?_⟩
  rw [ok t inc y r]
  exact ⟨.refl _ _,rfl⟩

theorem Observed.fixed (h : ∀ {t x y}, Agree all t a x y → p x = p y) :
    Observed all a p := by
  intro x
  exact ⟨∅,by simp,fun _ _ _ r => h r⟩

theorem Supported.plainResult {b : Format F false Y} (h : Supported all a (plain b) p) :
    Observed all a p := by
  intro x
  obtain ⟨s,sz,ok⟩ := h x
  refine ⟨s,sz,fun t inc y r => ?_⟩
  have e := ok t inc y r
  exact Prod.ext (Agree.scalar b e.1) e.2

namespace Supported

theorem fixed (h : ∀ {t x y}, Agree all t a x y →
    Agree all t b (p x).1 (p y).1 ∧ (p x).2 = (p y).2) :
    Supported all a b p := by
  intro x
  exact ⟨∅,by simp,fun _ _ _ r => h r⟩

theorem single (i : X → ℕ) (paid : ∀ x, 0 < (p x).2.count .load)
    (h : ∀ {t x y}, Agree all t a x y → i x ∈ t →
      Agree all t b (p x).1 (p y).1 ∧ (p x).2 = (p y).2) :
    Supported all a b p := by
  intro x
  exact ⟨{i x},by rw [Finset.card_singleton]; exact paid x,
    fun _ inc _ r => h r (inc (Finset.mem_singleton_self _))⟩

theorem input {f : W → X} (h : Supported all a b p)
    (v : ∀ {t x y}, Agree all t d x y → Agree all t a (f x) (f y)) :
    Supported all d b (fun w => p (f w)) := by
  intro w
  obtain ⟨s,sz,ok⟩ := h (f w)
  exact ⟨s,sz,fun t inc y r => ok t inc (f y) (v r)⟩

theorem output {f : Y → Z} (h : Supported all a b p)
    (v : ∀ {t x y}, Agree all t b x y → Agree all t c (f x) (f y)) :
    Supported all a c (fun x => post (p x) f) := by
  intro x
  obtain ⟨s,sz,ok⟩ := h x
  refine ⟨s,sz,fun t inc y r => ?_⟩
  have u := ok t inc y r
  exact ⟨v u.1,u.2⟩

theorem frame (h : Supported all a b p) :
    Supported all (.pair d a) (.pair d b) (carry p) := by
  intro x
  obtain ⟨s,sz,ok⟩ := h x.2
  refine ⟨s,sz,fun t inc y r => ?_⟩
  have u := ok t inc y.2 r.right
  exact ⟨r.left.pair u.1,u.2⟩

theorem bind {q : X × Y → Log Z} (h : Supported all a b p)
    (g : Supported all (.pair a b) c q) :
    Supported all a c (fun x => join (p x) (fun y => q (x,y))) := by
  intro x
  obtain ⟨s,sz,one⟩ := h x
  obtain ⟨u,uz,two⟩ := g (x,(p x).1)
  refine ⟨s ∪ u,(Finset.card_union_le s u).trans ?_,?_⟩
  · simpa [join] using Nat.add_le_add sz uz
  intro t inc y r
  have e := one t (fun _ hi => inc (Finset.mem_union_left _ hi)) y r
  have f := two t (fun _ hi => inc (Finset.mem_union_right _ hi)) (y,(p y).1) (r.pair e.1)
  exact ⟨f.1,congrArg₂ List.append e.2 (congrArg (List.cons Event.assign) f.2)⟩

theorem pipe {q : Y → Log Z} (h : Supported all a b p) (g : Supported all b c q) :
    Supported all a c (fun x => join (p x) q) :=
  h.bind (g.input (f := Prod.snd) Agree.right)

theorem branch {gate : X → Log Bool} {q : X → Log Y}
    (test : Observed all a gate) (yes : Supported all a b p) (no : Supported all a b q) :
    Supported all a b (fun x => choose (gate x) (fun _ => p x) (fun _ => q x)) := by
  intro x
  let f := fun z => if (gate x).1 then p z else q z
  have pick : Supported all a b f := by
    unfold f
    cases (gate x).1 <;> first | exact yes | exact no
  obtain ⟨s,sz,one⟩ := test x
  obtain ⟨u,uz,two⟩ := pick x
  refine ⟨s ∪ u,(Finset.card_union_le s u).trans ?_,?_⟩
  · simpa [choose,f] using Nat.add_le_add sz uz
  intro t inc y r
  have e := one t (fun _ hi => inc (Finset.mem_union_left _ hi)) y r
  have f' := two t (fun _ hi => inc (Finset.mem_union_right _ hi)) y r
  simp only [← e]
  exact ⟨f'.1,congrArg (fun es => (gate x).2 ++ .guard :: es) f'.2⟩

end Supported
end GMP.Execution.Locality
