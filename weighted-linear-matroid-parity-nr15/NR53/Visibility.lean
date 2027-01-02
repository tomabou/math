import NR53.Saturation

/-! The distinction between a single exposed pivot and a full block is
observable over the base field. A nonsignalling pivot remains zero even
at the generic point used to justify the decomposition. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H}

def Resolution.Visible (E : R.Resolution) :=
  ∀ k, D.c (R.hub k) = 0 → R.Blocks univ D.c (D.B (R.hub k)) → ¬E.full k

theorem visible_resolution (R : Hubs D H) :
    ∃ E : R.Resolution, E.Visible := by
  let K := FractionRing (Polynomial F)
  have : Infinite K := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) K)
  obtain ⟨t,g⟩ := (D.over K).exists_generic
  refine ⟨R.resolve g,?_⟩
  intro k h b u
  apply u
  have m := ((R.over K).all_blocks _).mp
    ((R.blocks_over K univ D.c (D.B (R.hub k))).mpr b) t g.1
  change algebraMap F K (D.c (R.hub k)) +
    (algebraMap F K ∘ D.B (R.hub k)) ⬝ᵥ (D.over K).out t = 0
  rw [m,h,map_zero,add_zero]

namespace Sealed
variable [Fintype H] (s : Sealed E M L)
include s

theorem quiet_coord (a : ¬(M k).live) (h : R.ofAxis i = k) :
    D.c i = 0 ∧ R.Blocks univ D.c (D.B i) := by
  have m := s.untouched i (by rwa [h])
  exact ⟨m.1,(s.exact_test _).mpr m.2⟩

theorem narrow_pivot (a : ¬(M k).wide) :
    D.c (R.hub k) = 0 ∧ R.Blocks univ D.c (D.B (R.hub k)) := by
  by_cases u : (M k).live
  · have h : L.used (R.hub k) := s.all _ (by
      simp only [Hubs.permits,R.own,ite_eq_right a]
      exact ⟨u,trivial⟩)
    have d := s.narrow _ h (by rwa [R.own])
    have b := E.source _ (s.space _ h)
    rw [d,dot_axis] at b
    refine ⟨b,(s.exact_test _).mpr ?_⟩
    intro i w
    change (D.B *ᵥ L.v i) (R.hub k) = 0
    by_cases m : M (R.ofAxis i) = M k
    · have p := (s.permits i w).2
      rw [ite_eq_right (show ¬(M (R.ofAxis i)).wide by rwa [m])] at p
      have e := s.board.alone (R.ofAxis i) (by rwa [m])
      have f : R.leader M (R.ofAxis i) = R.leader M k :=
        congrArg (fun r : Cell F I => R.ofAxis r.pin) m
      have z := p.trans (congrArg R.hub (e.symm.trans (f.trans (s.board.alone _ a))))
      subst i
      have g := D.form (L.v (R.hub k))
      rwa [d,axis_dot,← d] at g
    · have g := s.between _ h _ w (by rw [R.own]; exact Ne.symm m)
      rwa [d,axis_dot] at g
  · exact s.quiet_coord u (R.own _)

theorem status (v : E.Visible) :
    (M k).wide ↔ E.full k :=
  ⟨s.board.large _,fun h => by
    by_contra a
    have b := s.narrow_pivot a
    exact v k b.1 b.2 h⟩

theorem awake (v : E.Visible) : (M k).live ↔ ¬E.dark k := by
  refine ⟨s.board.bright _,fun b => ?_⟩
  by_contra d
  have n : ¬E.full k := fun e => d (s.board.touched _ ((s.status v).mpr e))
  have u : R.Blocks univ D.c (axis F (R.hub k)) := by
    rw [s.exact_test]
    intro i a
    rw [axis_dot]
    by_contra e
    have m := s.inner i a _ e
    exact d (by rw [R.own] at m; rw [m]; exact (s.permits i a).1)
  have m := (R.blocks_iff ..).mp u _ (E.pivot_member n b)
  simp [axis] at m

end Sealed
end NR53.Skew.Hubs
