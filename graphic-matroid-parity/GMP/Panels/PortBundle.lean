import GMP.Panels.PortCover

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Face.Stair Sum
open scoped Classical

variable {v w : h.Port Q D} {p : h.Loose} {J : h.Peak}

noncomputable def columns (Q : UMP.Selection m) (D : Finset (Fin n)) :=
  Matrix.of (h.row Q D)

noncomputable def movable (Q : UMP.Selection m) (D : Finset (Fin n)) :=
  univ.filter (h.variablePort Q D)

theorem row_support (nz : h.row Q D v x ≠ 0) : x ∈ h.scope Q D v := by
  rcases v with v|⟨J|p,g⟩|z
  · simpa [row,scope,atom,eq_comm] using nz
  · exact (h.projection (show h.projected J.val Q x ≠ 0 from nz)).2.1
  · simpa [row,last,scope,atom,eq_comm] using nz
  · simpa [row,scope,atom,eq_comm] using nz

theorem row_above (nz : h.row Q D v x ≠ 0) (hi : h.Outer i) (m : x ∈ h.members i) :
    h.base i < h.level x := by
  obtain ⟨J,g,rfl,rfl⟩ := h.scope_belongs (h.row_support nz) hi m
  have p : h.projected J.val Q x ≠ 0 := nz
  exact ((h.peak_used J).mp g).trans_eq (h.projection p).1.symm

theorem spread {f : h.Port Q D → Node n m} (nz : ∀ i, h.columns Q D i (f i) ≠ 0) :
    h.Spread (univ.image f) := by
  constructor
  · intro i hi x mx m y my n
    obtain ⟨v,_,rfl⟩ := mem_image.mp mx
    obtain ⟨w,_,rfl⟩ := mem_image.mp my
    obtain ⟨J,g,a,rfl⟩ := h.scope_belongs (h.row_support (nz v)) hi m
    obtain ⟨K,b,c,rfl⟩ := h.scope_belongs (h.row_support (nz w)) hi n
    have := Subtype.ext (a.trans c.symm)
    subst K
    rfl
  · intro i hi x mx m
    obtain ⟨v,_,rfl⟩ := mem_image.mp mx
    exact h.row_above (nz v) hi m

namespace Exact

variable {h} (d : h.Exact D Q)
include d

theorem bundle : Pf.Bundle t (h.activeSpace D Q) (h.columns Q D)
    (h.scope Q D) (h.movable Q D) := by
  refine ⟨h.scope_full d.1, fun _ _ _ => h.scope_unique, ?_, ?_⟩
  · intro v mv
    have a := (mem_filter.mp mv).2
    rcases v with v|⟨J|p,g⟩|z
    · cases a
    · exact (d.replaceable (h.peak J).1).restrict (h.active_piece D Q)
    · cases a
    · cases a
  · intro v mv
    rcases v with v|⟨J|p,g⟩|z
    · exact ⟨_,rfl,fun _ => rfl⟩
    · exact (mv (mem_filter.mpr ⟨mem_univ _,True.intro⟩)).elim
    · exact ⟨_,rfl,fun _ => rfl⟩
    · exact ⟨_,rfl,fun _ => rfl⟩

theorem root_det :
    (Pf.pull h.grid (h.columns Q D)).det = Pf.value t (h.support D Q).vertices :=
  d.contracted d.bundle (fun _ => h.spread)

end Exact
end GMP.Panels.FrozenChart
