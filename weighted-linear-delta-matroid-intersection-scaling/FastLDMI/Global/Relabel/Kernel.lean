import FastLDMI.Global.Finder.Local

/-! # Transporting a two-probe kernel through an index bijection -/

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

theorem dot (e : U ≃ V) (x y : V → K) :
    (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y := e.sum_comp fun i => x i * y i

theorem mv (e : U ≃ V) (B : Matrix V V K) (x : V → K) (i : U) :
    (B.submatrix e e *ᵥ (x ∘ e)) i = (B *ᵥ x) (e i) := dot e (B (e i)) x

theorem ker (c : ∀ i, i ∈ D ↔ e i ∈ d)
    (h : KernelTest (B.submatrix e e) D (f ∘ e) (y ∘ e)) :
    KernelTest B d f y := by
  intro z a b k q p v
  have m : Supp D (z ∘ e) := fun i r => k _ (mt (c i).mpr r)
  obtain ⟨t,r,n⟩ := h _ a b m ((dot ..).trans q) ((dot ..).trans p)
    (fun i u => (mv ..).trans (v _ ((c i).mp u)))
  exact ⟨funext fun i => by simpa using congrFun t (e.symm i),r,n⟩

theorem kernel (c : ∀ i, i ∈ D ↔ e i ∈ d) :
    KernelTest (B.submatrix e e) D (f ∘ e) (y ∘ e) ↔ KernelTest B d f y := by
  refine ⟨ker c,?_⟩
  intro h
  have w : ∀ j, j ∈ d ↔ e.symm j ∈ D :=
    fun j => by rw [c,Equiv.apply_symm_apply]
  apply ker w
  simpa [Matrix.submatrix_submatrix, Function.comp_def] using h

structure Frame (e : U ≃ V) (t : Slots U) (s : Slots V) : Prop where
  hub : ∀ i, e (t.hub i) = s.hub (e i)
  usable : ∀ i, i ∈ t.usable ↔ e i ∈ s.usable
  height : ∀ i, t.height i = s.height (e i)

end
end FastLDMI.Global.Relabel
