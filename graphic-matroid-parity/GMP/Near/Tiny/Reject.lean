import GMP.Near.Tiny.Filter

/-!
# Strict progress on each unsuccessful inspection
-/

namespace GMP.Near.Tiny.Site

variable {E : Type} {S : Bins.Snapshot E} {a : Site} {s x i ref : ℕ}
    {f : Filter} {P : ℕ → Prop} {r : Reply}

theorem State.stale (h : a.State S ref s x) (t : a.Tests f P)
    (pick : Candidate a.d (message f s x) r i) (gone : ¬S.active (a.row i)) :
    a.State S ref r.2.1 x ∧ a.remaining r.2.1 x < a.remaining s x := by
  obtain ⟨hi,pos,ne,_⟩ := h.hit t pick
  obtain ⟨p,drop⟩ := h.maintained.stale pick
  exact ⟨⟨h.maintained.erase p drop gone,h.exclusion.erase drop ne,h.bound⟩,
    drop.less (pending_iff.mpr ⟨hi,pos⟩) x⟩

theorem State.forbid (h : a.State S ref s x) (t : a.Tests f P)
    (pick : Candidate a.d (message f s x) r i)
    (bad : 0 < ref ∧ S.color (a.row i) = S.key ref) :
    a.State S ref r.2.2.1 r.2.2.2 ∧ a.remaining r.2.2.1 r.2.2.2 < a.remaining s x := by
  obtain ⟨hi,pos,ne,_⟩ := h.hit t pick
  obtain ⟨p,join⟩ := h.maintained.joined pick pos
  have target : r.2.2.2 = nextColor x (a.shade s i) := pick.exclusion
  obtain ⟨ok,b⟩ := h.exclusion.merge h.maintained hi pos bad target p join
  refine ⟨⟨ok,b,pick.small⟩,?_⟩
  rw [target] at join ⊢
  have mem : a.shade s i ∈ a.colors s :=
    colors_iff.mpr ⟨i,pending_iff.mpr ⟨hi,pos⟩,rfl⟩
  exact join.less pos mem ne h.exclusion.represented

end GMP.Near.Tiny.Site
