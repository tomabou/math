import GMP.Panels.FragmentSplit

/-!
# Forced auxiliary additions

Each step restores one tip and bud. The tip has no edges to the
vertices already restored. The bud is unrestricted.
-/

namespace GMP.Panels

open UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V F : Type} [DecidableEq V] [Field F]
  {t : State V F} {U W Z : Finset V} {u v y : V} {base : V → Bool}

inductive Hidden (t : State V F) (U : Finset V) : Finset V → Prop
  | refl : Hidden t U U
  | pair {W : Finset V} {u v : V} (prev : Hidden t U W)
    (member : (u,v) ∈ t.dummy) (edge : Adj t.A u v) (ne : u ≠ v)
    (tip : u ∉ W) (bud : v ∉ W) (away : ∀ z ∈ W, ¬Adj t.A u z) :
    Hidden t U (insert u (insert v W))

namespace Hidden

theorem sub (h : Hidden t U W) : U ⊆ W := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | pair _ _ _ _ _ _ _ ih =>
    exact fun _ m => mem_insert_of_mem (mem_insert_of_mem (ih m))

theorem trans (h : Hidden t U W) (r : Hidden t W Z) : Hidden t U Z := by
  induction r with
  | refl => exact h
  | pair _ p e n x y a ih => exact ih.pair p e n x y a

theorem extend (h : Hidden t U W) (cover : HasCover t.A U) : HasCover t.A W := by
  induction h with
  | refl => exact cover
  | pair _ _ e n x y _ ih => exact ih.pair x y n e

theorem delete (h : Hidden t U W) (my : y ∈ U) : Hidden t (U.erase y) (W.erase y) := by
  induction h with
  | refl => exact .refl
  | @pair W u v p m e n x z a ih =>
    have ny : u ≠ y := fun eq => x (eq.symm ▸ p.sub my)
    have nz : v ≠ y := fun eq => z (eq.symm ▸ p.sub my)
    rw [erase_insert_of_ne ny,erase_insert_of_ne nz]
    exact ih.pair m e n (fun f => x (mem_of_mem_erase f)) (fun f => z (mem_of_mem_erase f))
      (fun _ f => a _ (mem_of_mem_erase f))

variable [Fintype V]

theorem rigid (h : Hidden t U W) (bi : Bipartite base t.A)
    (r : Rigid t U) : Rigid t W := by
  induction h with
  | refl => exact r
  | @pair W u v _ _ _ ne tip bud away ih =>
    rw [← singleton_union]
    refine Rigid.link bi (by simp [tip,ne]) (mem_singleton_self _)
      (mem_insert_self _ _) (by simp) ?_ (by simpa using Rigid.empty t) (by simpa [bud])
    intro x mx z mz adj
    obtain rfl := mem_singleton.mp mx
    exact ⟨rfl,(mem_insert.mp mz).resolve_right (fun mem => away _ mem adj)⟩

end Hidden
end GMP.Panels
