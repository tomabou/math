import NR15.Digit.Finish

/-! A basis-preserving extension alone does not identify coefficient
vectors.  The stronger invariant here fixes the actual columns in the
quotient by the private columns.  It is stable under every clean sweep. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Trace
open NR53 Matrix Finset CrossInverse Neat

variable {F : Type} [Field F] {r p h k e : ℕ}
    {L : Mat F r p} {A : Mat F (r+h+h) (p+h)}
    {D : Prices (r+h+h) e} {B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F}
    {f : Fin (r+k) → Fin (r+h)} {g : Fin k → Fin h}
    {M : (Fin (r+h+h) → F) →ₗ[F] (Fin r → F)}

structure Projects (L : Mat F r p) (A : Mat F (r+h+h) (p+h))
    (M : (Fin (r+h+h) → F) →ₗ[F] (Fin r → F)) : Prop where
  real : ∀ i b, M (A.col (Fin.castAdd h i,b)) = L.col (i,b)
  aux : ∀ i b, M (A.col (Fin.natAdd p i,b)) = 0

def Exact (L : Mat F r p) (A : Mat F (r+h+h) (p+h)) := ∃ M, Projects L A M

theorem Exact.start (L : Mat F r p) : Exact (h:=0) L L :=
  ⟨LinearMap.id,fun _ _ => rfl,fun i _ => Fin.elim0 i⟩

theorem Projects.ker (u : Projects L A M) :
    space A (Extra.encode (∅ : Selection p) univ) ≤ LinearMap.ker M := by
  rw [space_extra]
  refine ⟨fun i hi => (notMem_empty _ hi).elim,?_⟩
  intro i _
  rw [plane,Submodule.span_le]
  rintro _ ⟨b,rfl⟩
  exact LinearMap.mem_ker.mpr (u.aux i b)

theorem Projects.onto {J : Selection p} (u : Projects L A M) (q : CompletePairs L J) :
    Function.Surjective M := by
  apply LinearMap.range_eq_top.mp
  rw [eq_top_iff,← (space_top.mp q).1]
  rw [space_le]
  intro j _
  rw [plane,Submodule.span_le]
  rintro _ ⟨b,rfl⟩
  exact ⟨_,u.real j b⟩

theorem factor {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z] (m : X →ₗ[F] Y) (n : X →ₗ[F] Z)
    (k : LinearMap.ker m ≤ LinearMap.ker n) (v : Function.Surjective m) :
    ∃ w : Y →ₗ[F] Z, ∀ x, w (m x) = n x := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective m (LinearMap.range_eq_top.mpr v)
  refine ⟨n.comp s,fun x => ?_⟩
  have e : s (m x) - x ∈ LinearMap.ker m := by
    rw [LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs (m x))
  exact sub_eq_zero.mp (by rw [LinearMap.comp_apply,← map_sub]; exact k e)

theorem Exact.sweep (u : Exact L A) (q : Sweep A D B f g) :
    Exact L (swept A D B f g) := by
  obtain ⟨m,r⟩ := u
  obtain ⟨s,w⟩ := factor _ m ((q.kernel ∅).trans r.ker) (q.loc.onto q.cross q.all)
  refine ⟨s,?_,?_⟩
  · intro i b
    rw [Sweep.col,glue_left,w]
    exact r.real i b
  intro i b
  rw [Sweep.col,glue_right,w]
  exact r.aux _ _

end NR15.Trace
