import GMP.Panels.Hidden

/-!
# Restoring pairs cannot introduce a new nontip exit
-/

namespace GMP.Panels.Hidden

open UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V F : Type} [DecidableEq V] [Field F]
  {t : State V F} {U W Z : Finset V} {u v y : V} {base : V → Bool}

variable [Fintype V]

theorem forced (bi : Bipartite base t.A) (ne : u ≠ v)
    (tip : u ∉ W) (bud : v ∉ W) (away : ∀ z ∈ W, ¬Adj t.A u z) (diff : u ≠ y)
    (cover : HasCover t.A ((insert u (insert v W)).erase y)) :
    v ≠ y ∧ HasCover t.A (W.erase y) := by
  let X : Finset V := {u}
  let Y := (insert v W).erase y
  let e := if base u then (u,v) else (v,u)
  have orient : e = (u,v) ∨ e = (v,u) := by unfold e; split <;> simp
  have only (z : V) (mem : z ∈ X ∪ Y) (adj : Adj t.A u z) : z = v := by
    have m := (mem_union.mp mem).resolve_left fun h => bi.flip adj (mem_singleton.mp h ▸ rfl)
    exact (mem_insert.mp (mem_of_mem_erase m)).resolve_right (fun h => away _ h adj)
  have bridge : ∀ f : V × V, t.A f.1 f.2 ≠ 0 → f.1 ∈ X ∪ Y → f.2 ∈ X ∪ Y →
      Cross X f → f = e := by
    rintro ⟨a,b⟩ edge ma mb cross
    obtain ⟨r,c⟩ := bi _ _ edge
    by_cases h : a ∈ X
    · obtain rfl := mem_singleton.mp h
      obtain rfl := only b mb (.inl edge)
      simp [e,r]
    · have inX : b ∈ X := by
        by_contra no
        exact cross (iff_of_false h no)
      obtain rfl := mem_singleton.mp inX
      obtain rfl := only a ma (.inr edge)
      simp [e,c]
  rw [erase_insert_of_ne diff,← singleton_union] at cover
  obtain ⟨M,proof⟩ := cover
  have on : OnSupport t (X ∪ Y) M := proof
  have forced := on.force subset_union_left (by simp [X]) bridge
  have my : v ∈ Y := by
    have m := (on.2 e forced).2
    have nv : v ∉ X := by simp [X,ne.symm]
    rcases orient with h|h <;> rw [h] at m
    · exact (mem_union.mp m.2).resolve_left nv
    · exact (mem_union.mp m.1).resolve_left nv
  have nz := (mem_erase.mp my).1
  have d : Disjoint X Y := by simp [X,Y,ne,tip]
  have rest := (on.split_bridge d (mem_singleton_self _) my orient forced bridge).2.1
  have eq : Y.erase v = W.erase y := by simp [Y,erase_insert_of_ne nz,bud]
  rw [eq] at rest
  exact ⟨nz,_,rest⟩

theorem exposed (h : Hidden t U W) (bi : Bipartite base t.A)
    (outside : ∀ e ∈ t.dummy, y ≠ e.1) (my : y ∈ W)
    (cover : HasCover t.A (W.erase y)) : y ∈ U ∧ HasCover t.A (U.erase y) := by
  induction h with
  | refl => exact ⟨my,cover⟩
  | @pair W u v _ m _ ne tip bud away ih =>
    have n : u ≠ y := (outside _ m).symm
    obtain ⟨nz,c⟩ := forced bi ne tip bud away n cover
    exact ih ((mem_insert.mp ((mem_insert.mp my).resolve_left n.symm)).resolve_left nz.symm) c

end GMP.Panels.Hidden
