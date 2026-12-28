import GMP.Near.Tiny.Merge

/-!
# Invariant preservation under removing one inactive occurrence
-/

namespace GMP.Near.Tiny.Site

variable {E : Type} {S : Bins.Snapshot E} {a : Site} {s i n ref x : ℕ}
    {q : Packet} {r : Reply}

theorem Local.erase (h : a.Local S s) (new : Positions a.d a.lib a.owner n)
    (drop : a.Erased s i n) (gone : ¬S.active (a.row i)) : a.Local S n := by
  refine ⟨h.width,new,?_,?_⟩
  · intro j hj live
    have ne : j ≠ i := fun e => gone (e ▸ live)
    rw [drop j hj,ite_eq_right ne]
    exact h.live _ hj live
  intro j hj k hk pos eq
  have left := drop.kept (pending_iff.mpr ⟨hj,pos⟩)
  have right := drop.kept (pending_iff.mpr ⟨hk,pos.trans_eq eq⟩)
  exact h.same j hj k hk (pending_iff.mp left.1).2 (left.2.trans (eq.trans right.2.symm))

theorem Block.erase (b : a.Block S ref s x) (drop : a.Erased s i n)
    (ne : a.shade s i ≠ x) : a.Block S ref n x := by
  rcases b with eq|⟨pr,j,hj,eq,key⟩
  · exact Or.inl eq
  have e : j ≠ i := fun ji => ne (ji ▸ eq)
  exact Or.inr ⟨pr,j,hj,by rw [drop j hj,ite_eq_right e,eq],key⟩

theorem Local.stale (h : a.Local S q.1) (c : Candidate a.d q r i) :
    Positions a.d a.lib a.owner r.2.1 ∧ a.Erased q.1 i r.2.1 := by
  have eq (j) (hj : j < a.d.1) :
      a.shade r.2.1 j = if j = i then 0 else a.shade q.1 j := by
    have v := c.stale.shade _ hj
    simpa only [modify,change,Bool.false_eq_true,ite_false,Tiny.erase,
      Nat.succ.injEq,shade] using v
  refine ⟨⟨c.stale.width,?_,fun j hj t ht => (c.stale.position j (hj.trans_le h.width) t ht).trans
    (h.pos.rank j hj t ht)⟩,fun j hj => eq j (hj.trans_le h.width)⟩
  intro j hj high
  change a.shade r.2.1 j = 0
  rw [eq j hj]
  split
  · rfl
  exact h.pos.high _ hj high

end GMP.Near.Tiny.Site
