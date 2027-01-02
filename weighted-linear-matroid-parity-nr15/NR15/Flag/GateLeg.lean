import NR15.Flag.GateSplit
import NR15.Tier.DirectStep

/-! Physical coordinate tests. An off-stem leg is visible in a
response, and its coordinate cannot occur in another child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {labels : C → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}


theorem testStar {j : Fin N} {Q : FamilyOut F (Fin N)}
    {S : Set (Fin N)} {p s : Fin N → ℤ}
    (r : Realizes p s Q (Wedge.stars F j S))
    (a : i ∈ S) (b : i ≠ j) :
    ∃ w d x y, Q w d x y ∧ response (coord F j) y i ≠ 0 := by
  by_contra! u
  have m : Submodule.span F (tightSet Q) ≤
      LinearMap.ker ((coord F i).comp (response (coord F j))) := by
    apply Submodule.span_le.mpr
    rintro y ⟨w,d,x,t⟩
    exact u w d x y t
  rw [r.span] at m
  have h := m (Submodule.subset_span (show basisElt F i * basisElt F j ∈ Wedge.stars F j S from
    Or.inr ⟨i,a,b,rfl⟩))
  change response (coord F j) (gen F (axis F i) * gen F (axis F j)) i = 0 at h
  rw [response_pair] at h
  simp [coord,axis,Ne.symm b] at h

theorem outsideStar {j : Fin N} {Q : FamilyOut F (Fin N)}
    {S : Set (Fin N)} {p s : Fin N → ℤ}
    (r : Realizes p s Q (Wedge.stars F j S))
    (a : i ∉ S) (b : i ≠ j) {w d x y} (h : Q w d x y) :
    response (coord F j) y i = 0 := by
  have m : Submodule.span F (tightSet Q) ≤
      LinearMap.ker ((coord F i).comp (response (coord F j))) := by
    rw [r.span]
    apply Submodule.span_le.mpr
    rintro u (rfl|⟨g,hg,_,rfl⟩)
    · change response (coord F j) (1 : Channel F (Fin N)) i = 0
      simp [response]
    have t : i ≠ g := by rintro rfl; exact a hg
    change response (coord F j) (gen F (axis F g) * gen F (axis F j)) i = 0
    rw [response_pair]
    simp [coord,axis,b,t]
  exact m (Submodule.subset_span (show y ∈ tightSet Q from ⟨w,d,x,h⟩))

end NR15.Flag.Pf.Tag.Setting
