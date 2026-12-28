import GMP.Near.Union.Height

/-!
# Steps of the depth-first traversal
-/

namespace GMP.Near.Union

open GMP.Cluster

variable {E : Type} {W : World E} {a : Cache} {c : Call} {p t : Work} {u v i : ℕ}

theorem Frontier.ignore (h : Frontier W c a (visit u::p))
    (none : ∀ i, ¬W.Wants c.1 c.2.2 u i) : Frontier W c a p := by
  refine ⟨fun _ he => h.nodes _ (.tail _ he),?_,?_⟩
  · intro q v t eq
    have old := h.deferred (visit u::q) v t (by rw [eq,List.cons_append])
    refine ⟨old.valid,old.smaller.tail,old.unknown,fun j w => ?_⟩
    exact (pending_visit.mp (old.remains j w)).resolve_left (none _)
  intro j
  rw [h.exact,pending_visit,or_iff_right (none j)]

theorem Frontier.zero (h : Frontier W c a (visit 0::p)) : Frontier W c a p :=
  h.ignore (fun _ w => w.1.1 rfl)

theorem Frontier.blocked (h : Frontier W c a (visit u::p)) (s : Stored W a)
    (hc : W.Legal c) (hu : Valid (count W.g) u) (b : Blocked W c.2.2 (tag W.g a c.1 u)) :
    Frontier W c a p :=
  h.ignore ((s.ok _ hc.1 _ hu).blocked b)

theorem Frontier.retire (h : Frontier W c a (close u::p)) :
    Frontier W c (mark W.g a c.1 c.2.2 u) p := by
  refine ⟨fun _ he => h.nodes _ (.tail _ he),?_,fun _ => (h.exact _).trans pending_close⟩
  intro q v t eq
  have old := h.deferred (close u::q) v t (by rw [eq,List.cons_append])
  have valid := h.deferred.top.valid
  have lt := old.smaller (close u) (.head _) (Nat.ne_of_gt valid.1)
  have ne : v ≠ u := fun e => lt.ne (congrArg W.rank e.symm)
  refine ⟨old.valid,old.smaller.tail,?_,fun _ w => pending_close.mp (old.remains _ w)⟩
  rw [mark_other valid old.valid ne]
  exact old.unknown

theorem Frontier.commit (h : Frontier W c a (close u::p)) (s : Stored W a)
    (hc : W.Legal c) :
    Stored W (mark W.g a c.1 c.2.2 u) ∧ credit (mark W.g a c.1 c.2.2 u) < credit a :=
  s.miss hc.1 hc.2.2 h.deferred.top.valid h.deferred.top.unknown h.deferred.top.failed

structure Miss (W : World E) (c : Call) (a : Cache) (u : ℕ) : Prop where
  valid : Valid (count W.g) u
  unknown : ¬Blocked W c.2.2 (tag W.g a c.1 u)
  localEmpty : ∀ i, ¬W.At (c.1,u,c.2.2) i

theorem Miss.children (m : Miss W c a u) (i : ℕ) :
    W.Wants c.1 c.2.2 u i ↔
      W.Wants c.1 c.2.2 (Near.children W.g u).1 i ∨
      W.Wants c.1 c.2.2 (Near.children W.g u).2 i := by
  rw [W.fork _ _ (Nat.ne_of_gt m.valid.1),or_iff_right (m.localEmpty _)]

theorem Miss.fork (m : Miss W c a u) (p : Work) (i : ℕ) :
    Pending W c (Union.fork W.g u p) i ↔ Pending W c (visit u::p) i := by
  rw [Union.fork,pending_visit,pending_visit,pending_close,pending_visit,m.children,or_assoc]

theorem Miss.lower (m : Miss W c a u) (p : Work) :
    Lower W (W.rank u) p →
      Lower W (W.rank u) (visit (Near.children W.g u).1 :: visit (Near.children W.g u).2 :: p) := by
  intro h
  apply Lower.push
  · exact h.push fun nz => W.shape.descend u m.valid _ ⟨nz,.inr rfl⟩
  exact fun nz => W.shape.descend u m.valid _ ⟨nz,.inl rfl⟩

theorem Miss.newGuard (m : Miss W c a u) :
    Guard W c a [visit (Near.children W.g u).1,visit (Near.children W.g u).2] u := by
  refine ⟨m.valid,m.lower _ (by simp [Lower]),m.unknown,?_⟩
  intro i ok
  rw [pending_visit,pending_visit,or_iff_left (pending_nil W c i)]
  exact (m.children i).mp ok

theorem Miss.preserve (m : Miss W c a u) (h : Guard W c a (visit u::p) v) :
    Guard W c a (Union.fork W.g u p) v := by
  refine ⟨h.valid,?_,h.unknown,fun i w => (m.fork p i).mpr (h.remains i w)⟩
  have lt : W.rank u < W.rank v := h.smaller _ (.head _) (Nat.ne_of_gt m.valid.1)
  apply Lower.push
  · apply Lower.push
    · exact h.smaller.tail.push fun _ => lt
    exact fun nz => (W.shape.descend u m.valid _ ⟨nz,.inr rfl⟩).trans lt
  exact fun nz => (W.shape.descend u m.valid _ ⟨nz,.inl rfl⟩).trans lt

end GMP.Near.Union
