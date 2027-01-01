import FastLDMI.HI.Visit
import FastLDMI.HI.Bud

/-!
# Discovery with both ends touching

The real pair and one auxiliary pair form a block immediately. The
lower endpoint becomes active. Its upper mate is retired and never
entered on an active list.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B : Board T I R K} {d : ℕ}
    {c g u x y : V T I R} {i : I} {j : R}

namespace Visit
variable (h : Visit B d i c g u) (fresh : j ∉ B.used)
include h

theorem doubled (j : R) :
    insert (bud j) (insert (tip j) ({g,u} : Finset (V T I R))) = slots ∅ {i} {j} := by
  rw [h.pair]
  exact (slots_insert ∅ {i} ∅ j).symm

theorem sides (j : R) (m : x ∈ ({g,u} : Finset (V T I R))) :
    x ≠ tip j ∧ x ≠ bud j :=
  ⟨fun e => h.not_tip j (e ▸ m),fun e => h.not_bud j (e ▸ m)⟩

include fresh

theorem virgin : Disjoint (insert (bud j) (insert (tip j) ({g,u} : Finset (V T I R))))
    B.known := by
  rw [h.doubled,Board.known,slots_disjoint]
  simp [h.unseen,fresh]

theorem double_claim :
    Claim B (B.openDouble d i j c g u) (insert (bud j) (insert (tip j) {g,u})) (bud j) c := by
  refine Claim.create ?_ (closed_outside (h.virgin fresh))
    (fun t => by rw [h.doubled]; simp) (mem_insert_self ..)
    (fun b => disjoint_left.mp (h.virgin fresh) (mem_insert_self ..) (h.old.marked b)) ?_ ?_
  · rw [slots_insert,h.cover,Board.known]
    ext; simp
  · exact singleton_subset_iff.mpr (mem_erase.mpr
      ⟨(h.sides j (x := u) (by simp)).2,by simp⟩)
  exact h.unused.symm.mono_left (singleton_subset_iff.mpr (by simp))

theorem double_layout :
    Layout B (B.openDouble d i j c g u) d {g,u} {tip j} c u (fun _ => c) := by
  have lab : tip (T := T) (I := I) j ∉ B.assigned :=
    fun m => fresh (mem_tip.mp (h.old.marked m))
  have off (x : V T I R) (m : x ∈ B.assigned) : x ≠ tip j := fun l => lab (l ▸ m)
  refine ⟨h.old,h.small,?_,h.unused,disjoint_singleton_right.mpr lab,
    disjoint_singleton_right.mpr (h.not_tip j),?_,?_,?_,?_,?_,rfl⟩
  · rw [(h.double_claim fresh).mark]
    have := h.not_bud j
    have : bud (T := T) (I := I) j ≠ tip j := bud_ne_tip _ _
    ext; grind
  · intro x hx
    exact (if_neg (off x hx)).trans (if_neg (disjoint_left.mp h.unused hx))
  · intro x hx
    exact (if_neg (h.off hx).2).trans (if_neg (off x hx))
  · intro x hx
    change (if x = tip j then B.level c else
      if x ∈ ({g,u} : Finset _) then B.level c+1 else B.level x) ≤ d
    rw [if_neg (h.sides j hx).1,if_pos hx,h.odd]
    omega
  · intro x hx
    change d ≤ 2 * (if x = tip j then B.level c else
      if x ∈ ({g,u} : Finset _) then B.level c+1 else B.level x)
    rw [if_neg (h.sides j hx).1,if_pos hx,h.odd]
    omega
  intro x hx
  exact ⟨h.old.live h.live,if_pos (mem_singleton.mp hx)⟩

theorem double_raised :
    Raised B (B.openDouble d i j c g u) d {g,u} {g,u} (bud j) (tip j) c g u (fun _ => c) := by
  have claim := h.double_claim fresh
  refine ⟨?_,h.double_layout fresh,h.early,fun _ m => .inl m,
    fun _ hx _ lab => h.first hx lab,((Board.mem_head _).mp claim.enters).2⟩
  refine ⟨⟨h.old.alt,bud_ne_tip _ _,h.edge,mem_insert_self ..,
      disjoint_left.mp h.unused (h.old.live h.live)⟩,rfl,
    fun m => fresh (mem_bud.mp m),fun m => fresh (mem_tip.mp m),
    h.not_bud j,h.not_tip j,h.live,fun _ m _ => m,?_⟩
  intro x hx n _
  by_contra e
  exact disjoint_left.mp h.fresh (mem_insert_self ..)
    (B.mem_block.mp (h.old.quiet _ hx n _ (h.old.alt.flip e))).1

theorem double_install : Install B (B.openDouble d i j c g u)
    (insert (bud j) (insert (tip j) {g,u})) (bud j) c d := by
  apply (h.double_raised fresh).install (h.double_claim fresh) rfl _ Subset.rfl
  intro act
  rcases mem_union.mp act with a|a
  · exact fresh (mem_tip.mp (h.old.marked (h.old.live a)))
  exact (h.sides j (x := u) (by simp)).1 (mem_singleton.mp a).symm

end Visit
end FastLDMI.HI
