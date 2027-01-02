import NR53.ReleaseAxes

/-! P.8. The active projection is still onto after any number of
disjoint top parts open together. For an opening, the virtual pivot
coordinate is read by its old normalized linear functional. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

variable {A : G → Set (Ext F (I → F))}

def Release (S : Hubs C G) (r : I → ℤ) (A : G → Set (Ext F (I → F))) :=
  ∀ k, A k = virtuals S k ∨
    Submodule.span F (stars F (S.hub k) {i | S.ofAxis i = k}) ≤
      Submodule.span F (leadingSet r (A k))

namespace EndTime
variable (h : EndTime g S B c p u t)
include h

omit [Fintype V] in
theorem restored (a : Release S g.sign A) : Restores S g.sign A := by
  intro k x v
  rcases a k with e|e
  · apply Submodule.subset_span
    refine ⟨x,by rwa [e],?_⟩
    rcases v with rfl|⟨i,rfl,rfl⟩
    · exact .nil
    · exact ((Exposure.atom g.sign 0 (S.tip i)).product
        (Exposure.atom g.sign 0 (S.hub (S.tag i)))).change (h.balanced.pair i) (zero_add _)
  · apply e
    apply Submodule.subset_span
    rcases v with rfl|⟨i,rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_,rfl,S.diff _,rfl⟩

theorem simultaneous [Fintype G] (a : Release S g.sign A) :
    Projects g.active (Submodule.map (Wedge.readout S C.c) (blends F A Set.univ)) := by
  rw [projects_iff]
  intro z m v
  have q : ∀ i, z i ≠ 0 → g.sign i = 1 :=
    fun i e => by rw [Guide.sign,(g.falls _).mpr (m _ e)]; decide
  have d := (h.restored a).lift h.balanced q v
  ext i
  by_contra n
  have e := ((leadHubs S g.sign 1).blocks_iff ..).mp d _ (h.tracks.all (m i n))
  rw [dot_axis] at e
  exact n e

end EndTime
end NR53.Skew.Hubs
