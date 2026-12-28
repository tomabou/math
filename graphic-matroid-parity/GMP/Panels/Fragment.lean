import UMP.HIMergeComplete

/-!
# The first bridge in a fragment decomposition

An odd fragment at the front of an arm has exactly one possible
edge to the rest. This remains true after deleting a vertex outside
the fragment. A cover then forces that edge, so the deleted vertex
cannot be the separator.
-/

namespace GMP.Panels.Fragment

open UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
  {c : Config V} {t : State V F} {z b x y : V} {U : Finset V}

theorem first (a : PrependPiece c t z b x U) (core : c.Core t)
    (u : V) (mu : u ∈ t.frag z) (v : V) (mv : v ∈ insert b U) (edge : Adj t.A u v) :
    u = z ∧ v = b := by
  have p := a.piece
  have lu := p.label u mu
  have lz := p.label _ p.tip
  have ru := p.outside mu (disjoint_right.mp a.apart mv) edge
  have pred (kv : t.known v = true) : c.rank t (t.parent v) ≤ c.rank t u :=
    core.ord.so1 _ _ kv lu edge.symm
  rcases mem_insert.mp mv with rfl|m
  · have lo := pred a.known
    rw [a.parent] at lo
    exact ⟨core.ord.unique _ _ lu lz (le_antisymm ru lo),rfl⟩
  obtain ⟨known,le,no⟩ := a.later _ m
  have eu := core.ord.unique _ _ lu lz (le_antisymm ru (le.trans (pred known)))
  have ep := core.ord.unique _ _ (core.ord.pred _ known) lz (le_antisymm ((pred known).trans ru) le)
  exact (no ep (eu ▸ edge)).elim

theorem cover_tail (a : PrependPiece c t z b x U) (core : c.Core t)
    (away : y ∉ (t.frag z).toFinset)
    (cover : HasCover t.A (((t.frag z).toFinset ∪ insert b U).erase y)) :
    y ≠ b ∧ HasCover t.A (U.erase y) := by
  rw [erase_union_distrib,erase_eq_of_notMem away] at cover
  let X := (t.frag z).toFinset
  let Y := (insert b U).erase y
  let e := if c.base z then (z,b) else (b,z)
  have orient : e = (z,b) ∨ e = (b,z) := by unfold e; split <;> simp
  have bridge : ∀ f : V × V, t.A f.1 f.2 ≠ 0 → f.1 ∈ X ∪ Y → f.2 ∈ X ∪ Y →
      Cross X f → f = e := by
    rintro ⟨u,v⟩ edge mu mv cross
    obtain ⟨r,l⟩ := core.bi u v edge
    by_cases h : u ∈ X
    · have off : v ∉ X := fun m => cross (iff_of_true h m)
      have inside : v ∈ Y := (mem_union.mp mv).resolve_left off
      obtain ⟨rfl,rfl⟩ := first a core u (List.mem_toFinset.mp h) v
        (mem_of_mem_erase inside) (.inl edge)
      simp [e,r]
    · have inX : v ∈ X := by
        by_contra no
        exact cross (iff_of_false h no)
      have inside : u ∈ Y := (mem_union.mp mu).resolve_left h
      obtain ⟨rfl,rfl⟩ := first a core v (List.mem_toFinset.mp inX) u
        (mem_of_mem_erase inside) (.inr edge)
      simp [e,l]
  obtain ⟨M,w⟩ := cover
  have on : OnSupport t (X ∪ Y) M := w
  have forced := on.force subset_union_left a.piece.odd bridge
  have mx : z ∈ X := List.mem_toFinset.mpr a.piece.tip
  have non : b ∉ X := disjoint_right.mp a.apart (mem_insert_self _ _)
  have my : b ∈ Y := by
    have mem := (on.2 e forced).2
    rcases orient with h|h <;> rw [h] at mem
    · exact (mem_union.mp mem.2).resolve_left non
    · exact (mem_union.mp mem.1).resolve_left non
  have diff := (mem_erase.mp my).1
  have rest := (on.split_bridge (a.apart.mono_right (erase_subset _ _)) mx my orient forced bridge).2.1
  have eq : Y.erase b = U.erase y := by simp [Y,erase_insert_of_ne diff,a.fresh]
  rw [eq] at rest
  exact ⟨diff.symm,_,rest⟩

end GMP.Panels.Fragment

