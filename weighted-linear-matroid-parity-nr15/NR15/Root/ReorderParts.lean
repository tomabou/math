import NR15.Root.Reorder

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

namespace M1
open DNS DNS.Spine
variable {J : Type} [Fintype J] [DecidableEq J] {l : J → J} {E : J ≃ I}
    {A B : Finset J} {u v : J → F}

def remap (E : J ≃ I) : Section J F → Section I F
  | .first S i w => .first (S.image E) (E i) (w ∘ E.symm)
  | .second S i => .second (S.image E) (E i)

variable {b : Section J F}

@[simp] theorem remap_axes (E : J ≃ I) (b : Section J F) :
    (remap E b).axes = b.axes.image E := by cases b <;> rfl

theorem Align.live (a : Align E h l) (t : Live l A B) :
    Live h (A.image E) (B.image E) :=
  ⟨image_mono _ t.1,a.choice t.2.1,t.2.2.image _⟩

theorem end_out {j : J} (E : J ≃ I) (t : End A u (axis F j)) :
    End (A.image E) (u ∘ E.symm) (axis F (E j)) := by
  rw [← comp_axis]
  constructor
  · rw [← on_rename]; simpa [Function.comp_assoc] using t.on
  exact (dot_comp ..).trans t.norm

theorem slice_in (m : x ∈ slice (A.image E) (u ∘ E.symm)) :
    x ∘ E ∈ slice A u := by
  refine ⟨(on_rename E).mpr m.1,?_⟩
  simpa [Function.comp_assoc] using (dot_comp E (u ∘ E.symm) x).trans m.2

theorem input_in (m : x ∈ (remap E b).W) : x ∘ E ∈ b.W := by
  cases b with
  | first => exact slice_in m
  | second S i =>
    obtain rfl : x = axis F (E i) := m
    change axis F (E i) ∘ E = axis F i
    rw [← comp_axis]
    simp [Function.comp_assoc]

theorem Align.filled (a : Align E h l) (t : Filled (K.submatrix E E) l A u) :
    Filled K h (A.image E) (u ∘ E.symm) := by
  intro g v x m
  rw [← dot_comp E]
  refine t _ ?_ _ (slice_in m)
  intro X p q
  apply v _ (a.live p)
  rw [← hit_rename]
  simpa [Function.comp_assoc] using q

theorem Align.cert (a : Align E h l) (t : b.Cert (K.submatrix E E) l) :
    (remap E b).Cert K h := by
  cases b with
  | first => exact ⟨a.closed t.1,end_out _ t.2.1,a.filled t.2.2⟩
  | second S i =>
    refine ⟨by rw [← a,t.1],?_⟩
    intro j
    obtain ⟨y,rfl⟩ := E.surjective j
    rw [mem_rename,t.2,← a,E.injective.eq_iff]

theorem Align.space (a : Align E h l)
    (r : b.W ⊆ Space (K.submatrix E E) l univ (f ∘ E)) :
    (remap E b).W ⊆ Space K h univ f := by
  intro x m g v
  rw [← dot_comp E]
  exact r (input_in m) _ (fun _ p t =>
    v _ ⟨subset_univ _,(a.live p).2⟩ ((hit_rename _).mp t))

theorem next_out (E : J ≃ I) (m : Later (K.submatrix E E) b.W A) :
    Later K (remap E b).W (A.image E) := by
  intro x t i q
  obtain ⟨j,p,rfl⟩ := mem_image.mp q
  rw [← dot_comp E]
  exact m _ (input_in t) _ p

theorem Align.reached (a : Align E h l) {L : List (Section J F)}
    (t : Reached (K.submatrix E E) l univ (f ∘ E) A L B) :
    Reached K h univ f (A.image E) (L.map (remap E)) (B.image E) := by
  induction t with
  | stop S z =>
    refine .stop _ ?_
    intro i t
    obtain ⟨j,m,rfl⟩ := mem_image.mp t
    exact z _ m
  | @head S T b L v m p g t ih =>
    rw [List.map_cons]
    refine .head (a.cert v) (by rw [remap_axes]; exact image_mono _ m)
      (a.space p) ?_ ?_
    · rw [remap_axes,← image_sdiff _ _ E.injective]
      exact next_out E g
    rwa [remap_axes,← image_sdiff _ _ E.injective]

end M1
end NR15.Root.Flag
