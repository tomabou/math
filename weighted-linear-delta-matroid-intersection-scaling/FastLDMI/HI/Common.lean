import FastLDMI.HI.Crown
import FastLDMI.HI.Bud

/-!
# Preparations for the common-exit contraction

The old contact from c reaches exactly the first entrance of each
branch. It reaches no old label in either branch. The first entrance
on the left is the unique retired vertex of this operation.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {j : R}

def reroute {U : Type} [DecidableEq U] (c r x : U) := if x = c then r else x

omit [Field K] in
theorem new_pair (fresh : j ∉ B.used) :
    Disjoint ({bud j,tip j} : Finset (V T I R)) B.known := by
  simp [Board.known,fresh]

omit [Field K] [Fintype T] in
theorem pair_union (j : R) (H : Finset (V T I R)) :
    insert (bud j) (insert (tip j) H) = {bud j,tip j} ∪ H := by
  ext; simp

namespace Joint
variable (h : Joint B d u v c c P Q)
include h

theorem first_touch (hi : i ∈ B.span (P ∪ Q)) (ed : Edge B.matrix z i) :
    B.rank c ≤ B.rank z := by
  obtain ⟨m,q⟩ := B.mem_span.mp hi
  exact (h.after q rfl).trans
    ((h.forest.outer _ (h.heads q)).link.limit _ (B.mem_block.mpr ⟨m,rfl⟩) _ ed)

theorem touched (hi : i ∈ B.span (P ∪ Q)) (ed : Edge B.matrix c i) :
    i ∈ P ∪ Q ∧ B.parent i = c := by
  obtain ⟨m,q⟩ := B.mem_span.mp hi
  have gate := (h.forest.outer _ (h.heads q)).link
  obtain ⟨eq,l⟩ := gate.exactHit _ (B.mem_block.mpr ⟨m,rfl⟩) _ ed (h.after q rfl)
  exact ⟨l.symm ▸ q,(congrArg B.parent l).trans eq.symm⟩

theorem interior (hi : i ∈ B.span (P ∪ Q)) :
    i ∈ P ∪ Q ∨ i ∈ B.assigned ∧ B.rank c < B.rank i := by
  rcases h.forest.label_cases h.heads hi with l|l
  · exact .inl l
  obtain ⟨m,q⟩ := B.mem_span.mp hi
  exact .inr ⟨l,(h.after q rfl).trans_lt ((h.forest.outer _ (h.heads q)).above _
    (B.mem_block.mpr ⟨m,rfl⟩) (B.label_ne l (h.heads q)))⟩

theorem off : c ∉ B.span (P ∪ Q) := fun m => h.free (B.mem_span.mp m).2

theorem two_rows (hf : f ∈ P) (pf : B.parent f = c) (hg : g ∈ Q) (pg : B.parent g = c)
    (hi : i ∈ B.span (P ∪ Q)) (ed : Edge B.matrix c i) : i = f ∨ i = g := by
  obtain ⟨m,p⟩ := h.touched hi ed
  rcases mem_union.mp m with l|l
  · exact .inl (h.fork.left.origin_unique h.forest l hf (p.trans pf.symm))
  exact .inr (h.fork.right.origin_unique h.forest l hg (p.trans pg.symm))

theorem tie_first (hf : f ∈ P) (pf : B.parent f = c)
    (hx : x ∈ P ∪ Q) (hi : i ∈ P ∪ Q) (ne : i ≠ x)
    (eq : B.parent i = B.parent x) : x = f ∨ i = f := by
  have base := (h.unique_parent hi hx ne eq).1
  rcases mem_union.mp hi with l|l
  · exact .inr (h.fork.left.origin_unique h.forest l hf (base.trans pf.symm))
  have m := (mem_union.mp hx).resolve_right (fun r =>
    ne (h.fork.right.origin_unique h.forest l r eq))
  exact .inl (h.fork.left.origin_unique h.forest m hf (eq.symm.trans (base.trans pf.symm)))

theorem inside_tied (m : i ∈ insert (bud j) (insert (tip j) (B.span (P ∪ Q))))
    (ne : i ≠ bud j) (no : i ∉ B.assigned) : i = tip j ∨ i ∈ P ∪ Q :=
  (mem_insert.mp ((mem_insert.mp m).resolve_left ne)).imp_right
    (fun k => (h.forest.label_cases h.heads k).resolve_right no)

theorem shared_shape (j : R) : Grown (bud j) (insert (bud j) (insert (tip j) (B.span (P ∪ Q)))) := by
  obtain ⟨s,k,q⟩ := h.forest.paired h.heads
  exact ⟨j,s,insert j k,rfl,mem_insert_self ..,by rw [q,slots_insert]⟩

variable [Fintype I] [Fintype R] (fresh : j ∉ B.used)
include fresh

theorem tie_claim (f : V T I R) :
    Claim B (B.attach d u v c f (P ∪ Q) j)
      (insert (bud j) (insert (tip j) (B.span (P ∪ Q)))) (bud j) c := by
  have dis := new_pair fresh
  have sub := h.forest.named_in h.heads
  have all : B.span (P ∪ Q) ⊆ B.known := filter_subset ..
  refine Claim.create ?_ ?_ ?_ (mem_insert_self ..)
    (fun b => fresh (mem_bud.mp (h.forest.marked b))) ?_
    ((Forest.fresh_heads h.heads).symm.mono_left (erase_subset ..))
  · rw [slots_insert,Board.known]
    have t : B.span (P ∪ Q) ⊆ slots univ B.seen B.used := all
    ext; grind
  · rw [pair_union]
    exact (closed_outside dis).union (B.closed_span _)
  · intro t
    have k := h.forest.no_single h.heads t
    simp only [mem_insert,not_or]
    exact ⟨by simp [root,bud],by simp [root,tip],k⟩
  intro x hx
  have k := sub (mem_of_mem_erase hx)
  have ne : x ≠ bud j := fun eq => fresh (mem_bud.mp (eq ▸ all k))
  exact mem_erase.mpr ⟨ne,mem_insert_of_mem (mem_insert_of_mem k)⟩

theorem tie_assigned (f : V T I R) :
    (B.attach d u v c f (P ∪ Q) j).assigned = B.assigned ∪ (P ∪ Q) ∪ {tip j} := by
  rw [(h.tie_claim fresh f).mark]
  ext i
  have a := h.forest.named_in h.heads
  have b := h.forest.label_cases (i := i) h.heads
  have all : B.span (P ∪ Q) ⊆ B.known := filter_subset ..
  have off : bud (T := T) (I := I) j ∉ B.known := by simpa [Board.known] using fresh
  have ne := bud_ne_tip (T := T) (I := I) j j
  grind

theorem tie_inactive (f : V T I R) :
    tip j ∉ (B.attach d u v c f (P ∪ Q) j).active := by
  intro act
  rcases mem_union.mp act with m|m
  · exact fresh (mem_tip.mp (h.forest.marked (h.forest.live m)))
  exact fresh (mem_tip.mp (B.mem_head.mp (h.heads (mem_of_mem_erase m))).1)

end Joint
end FastLDMI.HI
