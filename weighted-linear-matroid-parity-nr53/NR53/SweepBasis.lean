import NR53.Sweep
import NR53.Planes

/-! Every real selection has the same full-basis test after compression.
No surjection supplied by an outside procedure is needed to run a sweep. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Sweep
open Matrix Finset CrossInverse Neat
variable {F : Type} [Field F] {r p h k e : ℕ}
  {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e}
  {B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F}
  {f : Fin (r+k) → Fin (r+h)} {g : Fin k → Fin h}
  (s : Sweep A D B f g)
include s

theorem kernel (J : Selection p) :
    LinearMap.ker (squeeze D (required A) B (glue f g)) ≤ space A (Extra.encode J univ) := by
  have t (j : Fin h) (l : Bool) :
      A.col (Fin.natAdd p j,l) ∈ space A (Extra.encode J univ) := by
    apply plane_le ((Extra.mem_last _ _ _).mpr (mem_univ j))
    exact Submodule.subset_span (Set.mem_range_self l)
  apply s.loc.kernel_le s.cross s.all
  · intro i hi
    obtain ⟨j,rfl⟩ := tail_iff.mp ((s.cross.sides s.loc s.neat.bipartite).1 hi)
    have z : (required A).col (Fin.natAdd (r+h) j) = A.col (Fin.natAdd p j,false) :=
      funext (fun x => required_last A x j)
    rw [z]; exact t j false
  · intro i hi
    obtain ⟨j,rfl⟩ := tail_iff.mp ((s.cross.sides s.loc s.neat.bipartite).1 hi)
    rw [← s.neat.last j]; exact t j true

theorem dead (j : Fin h) (del : Fin.natAdd (r+h) j ∈ used B) :
    plane A (Fin.natAdd p j) ≤ LinearMap.ker (squeeze D (required A) B (glue f g)) := by
  rw [plane,Submodule.span_le]
  rintro _ ⟨l,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  cases l
  · funext x
    have t := s.loc.vanish s.cross del (glue f g x)
    rw [Matrix.mul_apply] at t
    simp only [required_last] at t
    exact t
  · rw [s.unit]
    funext x
    have t : glue f g x ≠ Fin.natAdd (r+h) j := fun eq =>
      (mem_sdiff.mp (s.all.member x)).2 (mem_union_left _ (eq.symm ▸ del))
    simp [t]

omit s in
theorem image_plane (i : Fin (p+k)) :
    Submodule.map (squeeze D (required A) B (glue f g)) (plane A (glue id g i)) =
      plane (swept A D B f g) i := by
  rw [plane,Submodule.map_span,← Set.range_comp,plane]
  rfl

theorem image (J : Selection p) :
    Submodule.map (squeeze D (required A) B (glue f g)) (space A (Extra.encode J univ)) =
      space (swept A D B f g) (Extra.encode J univ) := by
  have left (i : Fin p) :
      Submodule.map (squeeze D (required A) B (glue f g)) (plane A (Fin.castAdd h i)) =
        plane (swept A D B f g) (Fin.castAdd k i) := by
    simpa only [glue_left,id_eq] using
      (image_plane (A := A) (D := D) (B := B) (f := f) (g := g) (Fin.castAdd k i))
  have right (j : Fin k) :
      Submodule.map (squeeze D (required A) B (glue f g)) (plane A (Fin.natAdd p (g j))) =
        plane (swept A D B f g) (Fin.natAdd p j) := by
    simpa only [glue_right] using
      (image_plane (A := A) (D := D) (B := B) (f := f) (g := g) (Fin.natAdd p j))
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,space_extra]
    constructor
    · intro i hi
      rw [← Submodule.map_le_iff_le_comap,left]
      exact plane_le ((Extra.mem_first _ _ _).mpr hi)
    · intro j _
      by_cases del : Fin.natAdd (r+h) j ∈ used B
      · intro v hv
        change squeeze D (required A) B (glue f g) v ∈ space (swept A D B f g) (Extra.encode J univ)
        rw [LinearMap.mem_ker.mp (s.dead j del hv)]
        exact Submodule.zero_mem _
      obtain ⟨l,rfl⟩ := (s.tail j).mp del
      rw [← Submodule.map_le_iff_le_comap,right]
      exact plane_le ((Extra.mem_last _ _ _).mpr (mem_univ _))
  · rw [space_extra]
    constructor
    · intro i hi
      rw [← left]
      exact Submodule.map_mono (plane_le ((Extra.mem_first _ _ _).mpr hi))
    · intro j _
      rw [← right]
      exact Submodule.map_mono (plane_le ((Extra.mem_last _ _ _).mpr (mem_univ _)))

theorem full (J : Selection p) :
    CompletePairs (swept A D B f g) (Extra.encode J univ) ↔
    CompletePairs A (Extra.encode J univ) := by
  rw [space_top,space_top,Extra.count,Extra.count,card_univ,card_univ,
    Fintype.card_fin,Fintype.card_fin]
  apply and_congr _ (by omega)
  rw [← s.image]
  constructor
  · intro eq
    have t := Submodule.comap_map_eq (squeeze D (required A) B (glue f g))
      (space A (Extra.encode J univ))
    rw [eq,Submodule.comap_top,sup_eq_left.mpr (s.kernel J)] at t
    exact t.symm
  · intro eq
    rw [eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (s.loc.onto s.cross s.all)

theorem extension {L : Mat F r p} (ex : Extension L A) :
    Extension L (swept A D B f g) := by
  intro J Z
  constructor
  · intro t
    have x := s.neat_out.toPrivate.all t
    subst Z
    exact ⟨((ex J univ).mp ((s.full J).mp t)).1,rfl⟩
  · rintro ⟨j,rfl⟩
    exact (s.full J).mpr ((ex J univ).mpr ⟨j,rfl⟩)

end NR53.Sweep
