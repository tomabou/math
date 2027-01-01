import FastLDMI.Bundle.Span

/-!
# Parity under transformations that preserve the vertical plane

The largest possible number of horizontal coordinates is read as a
maximum with unit price at each coordinate. Filtered transport in
both directions shows that this number is unchanged.
-/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R : Rep V K} {J D : Finset V} {A : Change V K}

omit [Fintype V] in
theorem symm_count (J D : Finset V) :
    (J ∆ D).card + 2 * (J ∩ D).card = J.card + D.card := by
  have e : J ∆ D = (J \ D) ∪ (D \ J) := rfl
  rw [e,card_union_of_disjoint (by rw [disjoint_left]; simp; tauto)]
  have y := card_sdiff_add_card_inter J D
  have x := card_sdiff_add_card_inter D J
  rw [inter_comm] at x
  omega

theorem Shows.even (h : Shows P J) (p : Plane P) (g : J.card % 2 = 0) : Even P := by
  intro D e
  have t := h.parity p e
  have y := symm_count J D
  omega

theorem Same.even (h : Same P R) (e : Even P) : Even R :=
  fun J g => e _ ((h.test _).mpr g)

theorem count_score (J : Finset V) :
    score (fun _ => 1) J = 2 * (J.card : ℤ) - Fintype.card V := by
  simp [score_eq,cost]

theorem Preserves.even (h : Preserves (fun _ => 1) (fun _ => 1) A)
    (p : Plane P) (e : Even P) : Even (A * P) := by
  obtain ⟨J,w⟩ := p.peak (fun _ => 1)
  obtain ⟨D,z⟩ := (h.toIso.map p).peak (fun _ => 1)
  have a := (w.bound.map p h) D z.showAt
  have b := (h.under_iff p).mp z.bound J w.showAt
  rw [count_score,count_score] at a b
  have g := e J w.showAt
  apply z.showAt.even (h.toIso.map p)
  omega

omit [Fintype V] in
theorem pattern_even (i h : V) : (pattern i h).card % 2 = 0 := by
  have d := symm_count ({i} : Finset V) {h}
  rw [card_singleton,card_singleton] at d
  unfold pattern; omega

theorem coord_plane (J : Finset V) : Plane (graph J (0 : Matrix V V K)) := by
  apply (graph_plane ..).mpr; constructor <;> intros <;> simp

theorem stars_even {h : V} (a : Stars h P) : Even P := by
  obtain ⟨i,rfl⟩ := a
  exact (graph_shows ..).even (coord_plane _) (pattern_even ..)

theorem ray_even {h : V} {v : V → K} (p : Plane P) (a : Ray h v P) : Even P := by
  obtain ⟨i,n⟩ : ∃ i, v i ≠ 0 := by
    by_contra g; exact a.ne (funext fun i => by by_contra z; exact g ⟨i,z⟩)
  have t := a.tests (r := Star.unitVec K i) |>.mpr (by rw [Star.unit_dot]; exact n)
  have j := t.single p a.line (bot_put ..) (i := i) (by rw [X,top_put]; exact n)
  exact j.even p (pattern_even ..)

theorem Full.even {h : V} {A : Rep V K → Prop}
    (f : Full h A) (a : A P) : Even P := by
  obtain ⟨v,n⟩ := f.lines _ a
  exact ray_even (f.plane _ a) n

end FastLDMI.Polar
