import GMP.Local.Represent

/-!
# Closure under the triangular substitutions

The two nonbud neighbors of an exposed tip have the same level.
For a nested tip the only larger step is out through its bud,
which is never traversed in that direction.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem descent (hi : h.family.keep k i) (me : e ∈ t.dummy)
    (mx : x ∈ h.members i) (hit : Adj t.A e.1 x)
    (ne : y ≠ e.2) (adj : Adj t.A e.1 y) :
    y ∈ h.members i ∧ h.level y ≤ h.level x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have tip := h.guarded.closed e me _ (h.frame.date.member hi.1) x mx hit
    have my : y ∈ h.members i :=
      (h.walls.fence _ (h.frame.date.member hi.1) e me tip _ adj).resolve_right ne
    refine ⟨my,?_⟩
    by_cases sub : ∃ j ∈ h.children i, e.1 ∈ h.members j
    · obtain ⟨j,mj,u⟩ := sub
      have hj := (h.mem_children.mp mj).1
      rcases h.walls.fence _ (h.frame.date.member hj.1) e me u _ hit with m|rfl
      · exact (ih j (h.before hi mj) hj m).2
      exact h.along e me y adj
    push Not at sub
    have direct : h.exposedHere i e.1 := ⟨tip,sub⟩
    have a := h.complementary hi me direct mx hit
    have b := h.complementary hi me direct my adj
    omega

theorem lower_closed (hi : h.family.keep k i) (f : ℕ) :
    Local.Closed t (fun x => x ∈ h.members i ∧ h.level x ≤ f) := by
  intro e me x mem hit y ne adj
  obtain ⟨my,le⟩ := h.descent hi me mem.1 hit ne adj
  exact ⟨my,le.trans mem.2⟩

theorem carried (hi : i < h.family.size) (mx : x ∈ h.members i) :
    h.major x ∨ OnDummy t x := by
  rcases h.census hi mx with ⟨p,b,rfl⟩|m
  · exact .inl trivial
  exact .inr m

theorem lower_unit (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (mx : x ∈ h.members i) :
    ∃ C, h.Carrier C ∧ h.Killed C ∧ h.coefficients C = glyph (h.code x) ∧
      ∀ y, C y ≠ 0 → y ∈ h.members i ∧ h.level y ≤ h.level x :=
  h.represented run (h.lower_closed hi _) ⟨mx,le_rfl⟩ (fun _ v => h.carried hi.1 v.1)

end GMP.Panels.FrozenChart
