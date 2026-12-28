import GMP.Panels.Path

/-!
# A simultaneous Schur step with deletions

The zeroing condition is at whole positions. No general instruction
for deleting individual coefficients is needed. After a step, both
members of every remaining feasible pair were independently usable
with both consumed members of their level.
-/

namespace GMP.Panels.Board

open UMP.Root UMP.Root.UnitStep UMP.Profile

variable {R : Type} {B C : Board R} {i j a b : R} {h d : ℕ}

structure Advance {B : Board R} (p : B.Path h) (C : Board R) where
  levels : C.level = B.level
  height : ∀ i, C.level i ≤ h
  survives : R → Prop
  old : ∀ i, C.level i = 0 → C.source i = true → B.source i = true
  unused : ∀ i, C.level i = 0 → C.source i = true →
    i ≠ (p.pair 0).1 ∧ i ≠ (p.pair 0).2
  permitted : ∀ i a, C.A i a ≠ 0 → survives i ∧ survives a
  action : ∀ d (bound : d < h), ∀ i a, survives i → survives a →
    C.level i = d+1 → C.level a = d → C.A i a = (p.pivot d bound).update (B.A i) a

namespace Advance

variable {p : B.Path h} (g : Advance p C)

include g

theorem edge (step : Cross (C.A i) (C.A j) a b) :
    g.survives i ∧ g.survives j ∧ g.survives a ∧ g.survives b := by
  have first : C.A i a ≠ 0 ∨ C.A i b ≠ 0 := by
    by_cases e : C.A i a = 0
    · exact .inr (fun z => step (by rw [e,z,zero_mul,zero_mul]))
    exact .inl e
  have last : C.A j a ≠ 0 ∨ C.A j b ≠ 0 := by
    by_cases e : C.A j a = 0
    · exact .inr (fun z => step (by rw [e,z,mul_zero,mul_zero]))
    exact .inl e
  exact ⟨first.elim (fun z => (g.permitted _ _ z).1) (fun z => (g.permitted _ _ z).1),
    last.elim (fun z => (g.permitted _ _ z).1) (fun z => (g.permitted _ _ z).1),
    step.left.elim (fun z => (g.permitted _ _ z).2) (fun z => (g.permitted _ _ z).2),
    step.flip.left.elim (fun z => (g.permitted _ _ z).2) (fun z => (g.permitted _ _ z).2)⟩

theorem step (bound : d < h) (c : Cross (C.A i) (C.A j) a b)
    (ha : C.level a = d) (hb : C.level b = d) :
    Cross ((p.pivot d bound).update (B.A i)) ((p.pivot d bound).update (B.A j)) a b := by
  obtain ⟨li,lj,la,lb⟩ := g.edge c
  have hi : C.level i = d+1 := (column_level (ha.trans hb.symm) c).trans (by rw [ha])
  have hj : C.level j = d+1 :=
    (column_level (ha.trans hb.symm) (Cross.swap_columns c)).trans (by rw [ha])
  unfold Cross at c ⊢
  rwa [g.action d bound _ _ li la hi ha,g.action d bound _ _ li lb hi hb,
    g.action d bound _ _ lj la hj ha,g.action d bound _ _ lj lb hj hb] at c

theorem origins (left : C.level i = 0) (right : C.level j = 0)
    (hi : C.source i = true) (hj : C.source j = true) (ne : i ≠ j) :
    B.Quad i j (p.pair 0).1 (p.pair 0).2 := by
  have l : B.level i = 0 := g.levels ▸ left
  have r : B.level j = 0 := g.levels ▸ right
  have si := g.old i left hi
  have sj := g.old j right hj
  obtain ⟨e,f,se,sf,_⟩ := p.source
  obtain ⟨ie,if'⟩ := g.unused i left hi
  obtain ⟨je,jf⟩ := g.unused j right hj
  exact ⟨⟨_,.leaf l r si sj ne⟩,p.possible 0 (Nat.zero_le _),
    ⟨_,.leaf l e si se ie⟩,⟨_,.leaf l f si sf if'⟩,
    ⟨_,.leaf r e sj se je⟩,⟨_,.leaf r f sj sf jf⟩⟩

theorem route {xs : List (R × R)} (r : C.Route i j xs) :
    B.Quad i j (p.pair xs.length).1 (p.pair xs.length).2 := by
  induction r with
  | leaf l r a b ne => exact g.origins l r a b ne
  | @up i j a b xs minor tail ih =>
    have depth := (Route.up minor tail).length.1
    have bound : xs.length < h := depth.ge.trans (g.height i)
    have q : B.Quad a b (p.pivot xs.length bound).e (p.pivot xs.length bound).f := ih
    exact q.previous (g.step bound minor tail.length.1 tail.length.2) rfl rfl

theorem progress (r : C.Possible i j) :
    B.Quad i j (p.pair (C.level i)).1 (p.pair (C.level i)).2 := by
  obtain ⟨xs,t⟩ := r
  rw [t.length.1]
  exact g.route t

theorem possible (r : C.Possible i j) : B.Possible i j := (g.progress r).pair

end Advance
end GMP.Panels.Board
