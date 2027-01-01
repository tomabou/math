import FastLDMI.Frontier.Boundary

/-!
# Principal regularity and the one-dimensional trial kernel

The same elimination handles inactive trial axes, active auxiliaries
and the final support. In particular there is no nonsingularity
hypothesis on the auxiliary restriction alone.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}
variable {G G' : Grid V U K} {v w : V ⊕ U → K}

omit [DecidableEq U] in
theorem Pull.regular (c : Pull G E A) (D : Finset V) :
    Reg G (D.disjSum E) ↔ Shows (A * graph D 0) ∅ := by
  constructor
  · intro r
    apply shows_iff.mpr
    intro z y
    rw [mom_eq,← mulVec_mulVec] at y
    obtain ⟨t,e⟩ := (c.solution _).mp y
    have n := e.null (D:=D) ⟨z,rfl⟩
    have a : joined (graph D 0 *ᵥ z) t = 0 := funext (r _ n)
    have q := e.extract
    rw [a,extract_zero] at q
    exact (graph_shows D 0).inject (q.symm.trans (mulVec_zero _).symm)
  · intro a v n i
    by_cases z : v = 0
    · simp [z]
    obtain ⟨e,j⟩ := null_extract n
    have d := (c.solution _).mpr ⟨_,e⟩
    have k := (j.map A).erase a (by rw [mom_eq,d])
    exact (c.nonzero n z (unit_iff.mp c.iso.unit _ k)).elim

/-- A branch trial has a single exposed line in the old hub coordinates. -/
structure Trial (G : Grid V U K) (E : Finset U) (A : Change V K)
    (D J : Finset V) (h i : V) : Prop where
  iso : Iso A
  pull : Pull G E (turn K {h} * A)
  showAt : Shows (A * graph D 0) J
  single : Single h J i

def OneLine (G : Grid V U K) (E : Finset U) (D : Finset V) :=
  ∃ v, Null G (D.disjSum E) v ∧ v ≠ 0 ∧
    ∀ w, Null G (D.disjSum E) w → ∃ c : K, w = c • v

namespace Trial

variable (tr : Trial G E A D J h i)
include tr

omit [DecidableEq U] in
theorem plane : Plane (A * graph D 0) := tr.iso.map (coord_plane D)

omit [DecidableEq U] in
theorem scale (n : Null G (D.disjSum E) v) :
    ∃ c : K, A *ᵥ extract G v = c • primitive (A * graph D 0) h J i := by
  obtain ⟨e,o⟩ := null_extract n
  have z := (tr.pull.solution _).mpr ⟨_,e⟩
  rw [← mulVec_mulVec,(coordinates ..).2] at z
  exact ⟨_,single_line tr.showAt tr.plane tr.single (o.map A) z⟩

omit [DecidableEq U] in
theorem nonzero_scale (n : Null G (D.disjSum E) v) (d : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ A *ᵥ extract G v = c • primitive (A * graph D 0) h J i := by
  obtain ⟨c,r⟩ := tr.scale n
  refine ⟨c,fun z => ?_,r⟩
  rw [z,zero_smul] at r
  exact tr.pull.nonzero n d (unit_iff.mp tr.iso.unit _ r)

omit [DecidableEq U] in
theorem line : OneLine G E D := by
  obtain ⟨u,k⟩ := tr.showAt.primitive tr.plane tr.single
  rw [← mulVec_mulVec] at k
  have y : mom ((turn K {h} * A) *ᵥ graph D 0 *ᵥ u) = 0 := by
    rw [← mulVec_mulVec,k,(coordinates ..).2,Y,bot_put]
  obtain ⟨s,f⟩ := (tr.pull.solution _).mp y
  refine ⟨_,f.null (D:=D) ⟨u,rfl⟩,?_,fun w e => ?_⟩
  · intro z
    have m := f.extract
    rw [z,extract_zero] at m
    have y := primitive_one tr.showAt tr.plane h i
    unfold primitive at y
    rw [← k,← m,mulVec_zero] at y
    exact zero_ne_one y
  · obtain ⟨c,r⟩ := tr.scale e
    have a : extract G w = c • graph D 0 *ᵥ u := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr tr.iso.unit)
      rw [mulVec_smul,r,k]; rfl
    have j := tr.pull.injective (null_extract e).1 (f.scale c) a
    rw [joined_extract] at j
    exact ⟨c,j.trans (by ext k; cases k <;> rfl)⟩

end Trial

end
end FastLDMI.Polar.Frontier
