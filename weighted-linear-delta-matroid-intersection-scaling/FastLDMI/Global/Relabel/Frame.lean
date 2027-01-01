import FastLDMI.Global.Relabel.Kernel

/-! # Equivalence of admissibility, dominance, and successful probe pairs -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Relabel
open Finder Polar Bundle Arms
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : U ≃ V} {s : Slots V} {t : Slots U} {u : Record V K} {w : Record U K}
    {p : V} {i j k : U} {D E : Finset U} {d : Finset V}
    {B : Matrix V V K} {f x y : V → K} {X : Matrix U U K} {g z : U → K}
variable (a : Frame e t s) (c : ∀ i, i ∈ D ↔ e i ∈ d)

include c in
theorem pullback : ∀ j, j ∈ d ↔ e.symm j ∈ D := fun j => by rw [c,e.apply_symm_apply]

theorem image (e : U ≃ V) (D : Finset U) : ∀ i, i ∈ D ↔ e i ∈ D.image e :=
  fun i => by simp

include c in
theorem equal : D.image e = d := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ((image e D i).symm.trans (c i))

namespace Frame
include a

theorem symm : Frame e.symm s t :=
  ⟨fun j => by rw [← e.apply_symm_apply j,← a.hub,e.symm_apply_apply,e.symm_apply_apply],
    pullback a.usable,fun j => by rw [a.height,e.apply_symm_apply]⟩

theorem point (r : U ⊕ U) :
    e (Star.pointer t.hub r) = Star.pointer s.hub ((e.sumCongr e) r) := by
  cases r <;> first | rfl | apply a.hub

include c

theorem allowed (h : s.Allowed d) : t.Allowed D := by
  obtain ⟨p,q⟩ := Port.distinct_iff.mp h.2
  refine ⟨fun i v => (a.usable i).mpr (h.1 ((c _).mp v)),Port.distinct_iff.mpr ⟨?_,?_⟩⟩
  · intro i r j b k
    apply e.injective
    exact p ((c _).mp r) ((c _).mp b) (by rw [← a.hub,← a.hub,k])
  intro i r z
  exact q _ ((c i).mp r) (a.hub i ▸ (c _).mp z)

theorem beyond {b : Finset V} (z : ∀ i, i ∈ E ↔ e i ∈ b)
    (h : t.Beyond D E) : s.Beyond d b := by
  intro i h'
  obtain ⟨j,rfl⟩ := e.surjective i
  obtain ⟨k,v,g,u⟩ := h j ((c j).mpr h')
  refine ⟨e k,(z k).mp v,by rw [← a.hub,← a.hub,g],?_⟩
  rw [← a.height,← a.height]
  exact u.imp_left (congrArg e)

theorem success :
    t.Success (B.submatrix e e) (f ∘ e) D (y ∘ e) ↔ s.Success B f d y := by
  have k (r : U ⊕ U) : r ∈ D.disjSum D ↔ (e.sumCongr e) r ∈ d.disjSum d := by
    cases r <;> simp [c]
  have z := kernel (B:=s.pair B) (f:=f ∘ Star.pointer s.hub) (y:=y ∘ Star.pointer s.hub) k
  have p : Star.pointer s.hub ∘ e.sumCongr e = e ∘ Star.pointer t.hub :=
    funext fun r => (a.point r).symm
  simpa only [Slots.Success,Slots.pair,Matrix.submatrix_submatrix,Function.comp_assoc,p] using z

end Frame

end
end FastLDMI.Global.Relabel
