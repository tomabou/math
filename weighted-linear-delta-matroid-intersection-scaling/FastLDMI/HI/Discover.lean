import FastLDMI.HI.Double

/-!
# Immediate contraction is valid even for one touching end

In the odd piece with vertices tip, g and u, deleting u leaves the
forced edge tip-g. This argument uses c-g and does not require c-u.
Thus the implementation can perform the same immediate contraction on
every discovery. This also makes every current non-root block a blossom.
It still uses at most one auxiliary pair per discovered real pair.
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
include h fresh

omit fresh in
theorem double_step (m : x ∈ ({g,u} : Finset (V T I R))) :
    (B.openDouble d i j c g u).level x = B.level c + 1 :=
  (if_neg (h.sides j m).1).trans (if_pos m)

theorem piece :
    Piece (B.openDouble d i j c g u).matrix (B.openDouble d i j c g u).rank u
      {tip j,g,u} := by
  have r := h.double_raised fresh
  have s := r.patch
  have eg := h.sides j (mem_insert_self g ({u} : Finset _))
  have eu := h.sides j (x := u) (by simp)
  have edge := (s.tip_edge eg.2 eg.1).mpr ⟨s.ins.inner,h.edge⟩
  have eq : ({tip j,g,u} : Finset (V T I R)).erase u = {tip j,g} := by
    have := h.ne; ext; grind
  refine ⟨by simp,eq.symm ▸ Unique.pair s.alt edge,?_⟩
  intro z hz y ny hit
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact (r.bound (by simp : u ∈ ({g,u} : Finset (V T I R)))).le
  · exact False.elim (ny (mem_insert.mpr (s.retired hit)))
  exact le_rfl

theorem new_trace : Trace (B.openDouble d i j c g u).toFrame d (insert j B.used)
    c (bud j) u {bud j,tip j,g,u} := by
  let C := B.openDouble d i j c g u
  have r := h.double_raised fresh
  have eu := h.sides j (x := u) (by simp)
  apply Trace.reserve
  refine ⟨.last ⟨r.bud_gate,r.bud_above (by simp) eu.2,?_,?_⟩,
    r.advance.closed (h.old.closed_unknown (h.virgin fresh)),{i},{j},h.doubled j,?_,?_⟩
  · have mem : bud j ∉ ({tip j,g,u} : Finset (V T I R)) :=
      fun m => (mem_insert.mp m).elim (bud_ne_tip _ _) (h.not_bud j)
    rw [erase_insert mem]
    exact h.piece fresh
  · change 2 * C.level c < d
    rw [r.layout.oldlevel _ r.assigned]
    exact h.early
  · change C.mask u = C.mask c ∆ {i}
    rw [r.layout.oldmask _ r.assigned]
    exact if_pos rfl
  change C.level u = C.level c + ({i} : Finset I).card
  rw [h.double_step (x := u) (by simp),r.layout.oldlevel _ r.assigned,card_singleton]

theorem double : Forest (B.openDouble d i j c g u) d := by
  let C := B.openDouble d i j c g u
  have r := h.double_raised fresh
  have s := r.patch
  have good : u ∈ C.active := mem_union_right _ (mem_singleton_self _)
  apply (h.double_install fresh).forest
  refine ⟨.inr ⟨j,{i},{j},rfl,mem_singleton_self _,h.doubled j⟩,fun _ m => r.bud_above m,
    r.bud_gate,h.live,h.early,?_,?_,?_⟩
  · intro x m active
    have eq : x = u := mem_singleton.mp ((mem_union.mp active).resolve_left
      (fun a => disjoint_left.mp (h.virgin fresh) m (h.old.marked (h.old.live a))))
    rw [eq]; exact ⟨_,Subset.rfl,h.new_trace fresh⟩
  · intro x m ne _ no y edge
    rcases mem_insert.mp ((mem_insert.mp m).resolve_left ne) with rfl|k
    · rcases s.tip_shut edge with eq|l
      · rw [eq]; exact mem_insert_self ..
      exact mem_insert_of_mem (mem_insert_of_mem l.1)
    rcases mem_insert.mp k with rfl|m
    · exact mem_insert_of_mem (mem_insert.mpr (s.retired edge))
    rw [mem_singleton.mp m] at no
    exact False.elim (no good)
  intro x m ne _ gt
  rcases mem_insert.mp ((mem_insert.mp m).resolve_left ne) with rfl|k
  · rw [r.same,h.odd] at gt
    omega
  rw [h.double_step k,h.odd] at gt
  omega

end Visit
end FastLDMI.HI
