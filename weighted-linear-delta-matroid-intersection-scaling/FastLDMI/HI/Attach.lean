import FastLDMI.HI.Reparent

/-!
# Contraction with a common exit
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] {B : Board T I R K} {d : ℕ}
    {c f g i u v x z : V T I R} {P Q : Finset (V T I R)} {j : R}

namespace Joint
variable (h : Joint B d u v c c P Q) (fresh : j ∉ B.used)
    (hf : f ∈ P) (pf : B.parent f = c)
    (small : ∀ x, B.rank x < Fintype.card (V T I R))
include h fresh hf pf small

theorem tie_redirect : Redirect B (B.attach d u v c f (P ∪ Q) j) (P ∪ Q) {tip j}
    (insert (bud j) (insert (tip j) (B.span (P ∪ Q)))) c (bud j) f (reroute c (tip j)) := by
  have r := h.tie_raised fresh hf pf small
  refine ⟨r.bud_gate,?_,fun _ m => h.anchor r (if_pos rfl) m,
    fun _ m _ n => h.monotone r m n,?_,?_⟩
  · rw [(h.tie_claim fresh f).mark]
    exact subset_union_right
  · intro x hx act i hi ne eq
    have nf : x ≠ f := by
      intro same
      subst x
      rcases mem_union.mp act with k|k
      · exact (B.mem_head.mp (h.heads hx)).2 (h.forest.live k)
      exact (mem_erase.mp k).1 rfl
    exact (h.tie_first hf pf hx hi ne eq).resolve_left nf
  intro z hz x hx
  rw [mem_singleton.mp hz]
  exact r.bound (h.forest.named_in h.heads hx)

theorem tie_routes (m : i ∈ insert (bud j) (insert (tip j) (B.span (P ∪ Q))))
    (act : i ∈ (B.attach d u v c f (P ∪ Q) j).active) :
    ∃ S ⊆ insert (bud j) (insert (tip j) (B.span (P ∪ Q))),
      Trace (B.attach d u v c f (P ∪ Q) j).toFrame d (insert j B.used) c (bud j) i S := by
  have r := h.tie_raised fresh hf pf small
  have pub := h.tie_publication fresh hf pf small
  have red := h.tie_redirect fresh hf pf small
  have dis := new_pair fresh
  have b : Disjoint B.known ({tip j} : Finset (V T I R)) :=
    disjoint_singleton_right.mpr r.patch.tip
  have a : Disjoint ({bud j,tip j} : Finset (V T I R)) (B.span (P ∪ Q)) :=
    dis.mono_right (filter_subset ..)
  obtain ⟨S,q,w⟩ := pub.routes red b h.fork.split a (pair_union ..)
    (fun _ hi live => False.elim (disjoint_left.mp dis hi (h.forest.marked (h.forest.live live))))
    (h.side r (if_pos rfl) subset_union_left h.fork.left (h.nonempty rfl))
    (h.side r (if_pos rfl) subset_union_right h.fork.right (h.flip.nonempty rfl))
    (fun _ hi n => mem_of_mem_erase ((mem_union.mp hi).resolve_left n)) m act
  exact ⟨S,q,w.reserve⟩

theorem attach : Forest (B.attach d u v c f (P ∪ Q) j) d := by
  have r := h.tie_raised fresh hf pf small
  have pub := h.tie_publication fresh hf pf small
  have red := h.tie_redirect fresh hf pf small
  apply (h.tie_install fresh hf pf small).forest
  refine ⟨.inr (h.shared_shape _),fun _ m => r.bud_above m,r.bud_gate,r.patch.parent,
    r.early,fun _ m => h.tie_routes fresh hf pf small m,?_,?_⟩
  · intro i hi ne was no y ed
    rcases h.inside_tied hi ne was with e|mem
    · rw [e] at ed
      rcases r.patch.tip_shut ed with eq|k
      · rw [eq]; exact mem_insert_self ..
      exact mem_insert_of_mem (mem_insert_of_mem k.1)
    have eq : i = f := by
      by_contra diff
      exact no (mem_union_right _ (mem_erase.mpr ⟨diff,mem⟩))
    rw [eq] at ed
    exact mem_insert_of_mem (mem_insert.mpr (r.patch.retired ed))
  intro i hi ne was lt
  rcases h.inside_tied hi ne was with e|mem
  · rw [e,r.same] at lt
    have := r.early
    omega
  exact pub.high red mem

end Joint
end FastLDMI.HI
