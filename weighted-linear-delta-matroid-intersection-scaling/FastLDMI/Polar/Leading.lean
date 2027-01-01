import FastLDMI.Polar.Layer

/-!
# Form of the leading plane in a maximizing chart
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {J : Finset V} {q : V → ℤ} {A : Matrix V V K}

def tight (w : V → ℤ) (B : Matrix V V K) := lead (-w) w B

omit [Fintype V] [DecidableEq V] in
theorem tight_apply (w : V → ℤ) (B : Matrix V V K) (i j : V) :
    tight w B i j = if w i + w j = 0 then B i j else 0 := by
  rw [tight,lead_apply,Pi.neg_apply]
  split_ifs <;> first | rfl | omega

omit [Fintype V] [DecidableEq V] in
theorem tight_alt (h : Alt A) (q : V → ℤ) : Alt (tight q A) := by
  constructor
  · intro i; simp [tight_apply,h.diag]
  · intro i j
    simp only [tight_apply,add_comm (q j) (q i)]
    split; exact h.skew i j; simp

theorem graph_lead (q : V → ℤ) (J : Finset V) (A : Matrix V V K) :
    lead (price q) (scale q J) (graph J A) =
      graph J (tight (scale q J) A) := by
  apply pair_ext J
  · rw [upper_graph]
    change lead (scale q J) (scale q J) (upper J (graph J A)) = _
    rw [upper_graph,lead_one]
  · rw [lower_graph]
    change lead (price q ∘ other J) (scale q J) (lower J (graph J A)) = _
    rw [price_other,lower_graph]; rfl

theorem Shows.face_graph (e : Shows P J) (q : V → ℤ) :
    faceAt P q J = graph J (tight (scale q J) (slope P J)) := by
  rw [faceAt,e.norm_graph,graph_lead]

theorem Peak.basis (h : Peak P q J) (p : Plane P) :
    BasisAt P q (score q J) (norm P J) (scale q J) :=
  ⟨Same.norm h.showAt,rfl,h.filtered p⟩

theorem Peak.layer (h : Peak P q J) (p : Plane P) : Layer P q (score q J) (faceAt P q J) := by
  refine ⟨⟨_,_,h.basis p,Same.refl _⟩,?_⟩
  rw [h.showAt.face_graph,graph_plane]
  exact tight_alt (h.showAt.alt p) _

theorem Plane.layer_exists (p : Plane P) (q : V → ℤ) :
    ∃ w X, Layer P q w X := by
  obtain ⟨_,h⟩ := p.peak q
  exact ⟨_,_,h.layer p⟩

theorem graph_coset (J : Finset V) (A : Matrix V V K) :
    norm (graph J A) J = graph J A := by
  simp [norm]

theorem graph_allowed (w : V → ℤ) (A : Matrix V V K) (J : Finset V)
    (h : Respects (-scale w J) (scale w J) A) : Peak (graph J A) w J := by
  refine Peak.of_allowed (graph_shows ..) ?_
  rw [slope,graph_coset,lower_graph]; exact h

theorem coord_layer (J : Finset V) (q : V → ℤ) :
    Layer (graph J (0 : Matrix V V K)) q (score q J) (graph J 0) := by
  have h := (graph_allowed q (0 : Matrix V V K) J (Respects.zero ..)).layer
    ((graph_plane ..).mpr ⟨fun _ => rfl,fun _ _ => (neg_zero).symm⟩)
  rwa [faceAt,graph_coset,graph_lead,tight,lead_zero] at h

end
end FastLDMI.Polar
