import FastLDMI.Polar.Ray

/-!
# Passing exact tests through one positive edge

An exposure with the required cost at the upper end has the same
primitive line at both ends. Testing at the lower end also suffices
to certify an exact exposure at the upper end.
-/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R S : Rep V K} {J : Finset V} {r : V → K}
  {h i : V} {A : Matrix V V K} {q : V → ℤ} {l w : ℤ}

theorem Single.stem_grow (e : Single h J i) (q : V → ℤ) (l : ℤ) {A : Matrix V V K} (alt : Alt A) :
    stem i (tight (scale (grow q h l) J) A) = stem i (tight (scale q J) A) := by
  ext j
  rw [stem_cell,stem_cell,tight_apply,tight_apply,e.grow_at,e.grow_at,if_pos rfl]
  by_cases n : j = i
  · subst j; simp [alt.diag]
  rw [if_neg n]
  congr 1
  split_ifs <;> first | rfl | omega

theorem centered_grow (e : Single h J i) (a : 0 < l)
    (b : Respects (-scale q J) (scale q J) A) :
    Centered i (tight (scale (grow q h l) J) A) := by
  intro j n k m
  rw [tight_apply,e.grow_at,e.grow_at,if_neg n,if_neg m]
  split
  · by_contra z
    have d := b (i := j) (j := k) z
    rw [Pi.neg_apply] at d
    omega
  · rfl

theorem Layer.even (g : Layer P q w R) (e : Even P) : Even R :=
  fun J h => e J ((g.test _).mp h).1

theorem Layer.at_graph (g : Layer P q w R) (s : Shows P J) (z : score q J = w) :
    Same R (graph J (tight (scale q J) (slope P J))) := by
  have t := Same.norm ((g.test J).mpr ⟨s,z⟩)
  rwa [g.at_eq s z,s.face_graph] at t

theorem Layer.read (g : Layer P q w R) (p : Plane P) (e : Single h J i)
    (s : Shows P J) (z : score q J = w) :
    Tests R h r ↔ r ⬝ᵥ stem i (tight (scale q J) (slope P J)) ≠ 0 := by
  rw [(g.at_graph s z).tests]
  have x := tight_alt (s.alt p) (scale q J)
  rw [(graph_shows ..).test_iff ((graph_plane ..).mpr x) e,slope,graph_coset,lower_graph]

theorem rises (p : Plane P) (g : Layer P q w R) (e : Even P) (a : 0 < l)
    (s : Shows R J) (one : Single h J i) :
    ∃ S, Layer P (grow q h l) (w + shift V l) S ∧
      Ray h (stem i (tight (scale q J) (slope P J))) S := by
  obtain ⟨j,b⟩ := (g.test _).mp s
  have u := g.under.grow e _ a.le h
  have v := (achieves_grow g.under e a (h := h) j).mpr ⟨b,i,one⟩
  have t : Peak P (grow q h l) J := ⟨j,by rw [v]; exact u⟩
  have z := t.layer p
  rw [v] at z
  have t₀ : Peak P q J := ⟨j,by rw [b]; exact g.under⟩
  have y := (centered_grow one a (t₀.allowed p)).ray (tight_alt (j.alt p) _) one
  rw [one.stem_grow _ _ (j.alt p)] at y
  exact ⟨_,z,y.same (z.at_graph j v).symm⟩

theorem edge_test (p : Plane P) (g : Layer P q w R) (e : Even P) (a : 0 < l) :
    Tests R h r ↔
      ∃ S, Layer P (grow q h l) (w + shift V l) S ∧ Tests S h r := by
  constructor
  · intro t
    obtain ⟨J,i,x,s⟩ := t.has_single g.plane (g.even e)
    obtain ⟨S,f,y⟩ := rises p g e a s x
    obtain ⟨j,z⟩ := (g.test _).mp s
    exact ⟨S,f,y.tests.mpr ((g.read p x j z).mp t)⟩
  · rintro ⟨S,f,t⟩
    obtain ⟨J,x⟩ := f.plane.chart
    obtain ⟨j,z⟩ := (f.test _).mp x
    obtain ⟨v,i,b⟩ := (achieves_grow g.under e a j).mp z
    rw [g.read p b j v]
    rw [f.read p b j z,b.stem_grow _ _ (j.alt p)] at t
    exact t

end
end FastLDMI.Polar
