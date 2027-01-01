import FastLDMI.Global.Relabel.Frame

/-! # The same labeled responses on two index types -/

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

structure Same (e : U ≃ V) (w : Record U K) (u : Record V K) : Prop where
  indices : ∀ i, i ∈ w.indices ↔ e i ∈ u.indices
  height : ∀ i, w.height i = u.height (e i)
  vector : ∀ i j, w.vector i j = u.vector (e i) (e j)
  pick : ∀ i j, j ∈ w.pick i ↔ e j ∈ u.pick (e i)

namespace Same
variable (b : Same e w u)
include b

theorem symm : Same e.symm u w :=
  ⟨pullback b.indices,fun i => by rw [b.height,e.apply_symm_apply],
    fun i j => by rw [b.vector,e.apply_symm_apply,e.apply_symm_apply],
    fun i j => by rw [b.pick,e.apply_symm_apply,e.apply_symm_apply]⟩

theorem row (i : U) : w.vector i = u.vector (e i) ∘ e := funext (b.vector i)

theorem free (r : Free u.vector u.indices) : Free w.vector w.indices := by
  intro z
  obtain ⟨p,q⟩ := r (z ∘ e.symm)
  refine ⟨p ∘ e,?_⟩
  intro i k
  rw [b.row,dot,q _ ((b.indices _).mp k),Function.comp_apply,e.symm_apply_apply]

theorem higher : w.higher i (y ∘ e) ↔ u.higher (e i) y := by
  constructor
  · rintro ⟨j,h,m,z⟩
    rw [b.row,dot] at z
    rw [b.height,b.height] at m
    exact ⟨e j,(b.indices _).mp h,m,z⟩
  rintro ⟨j,h,m,z⟩
  obtain ⟨k,rfl⟩ := e.surjective j
  exact ⟨k,(b.indices _).mpr h,by rw [b.height,b.height];exact m,
    by rw [b.row,dot];exact z⟩

theorem inequality (p : D ≠ w.pick i) : D.image e ≠ u.pick (e i) := by
  intro t
  apply p
  ext j
  rw [b.pick,← t]
  exact image e D j
end Same

end
end FastLDMI.Global.Relabel
