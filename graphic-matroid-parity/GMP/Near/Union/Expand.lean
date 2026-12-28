import GMP.Near.Union.Progress

/-!
# Scheduling the children after a local miss
-/

namespace GMP.Near.Union

open GMP.Cluster

variable {E : Type} {W : World E} {a : Cache} {c : Call} {p q t : Work} {u v i : ℕ}

theorem visit_split (h : visit u::p = q ++ close v::t) :
    ∃ r, q = visit u::r ∧ p = r ++ close v::t := by
  rcases List.cons_eq_append_iff.mp h with ⟨_,bad⟩|ok
  · have eq : close v = visit u := (List.cons.inj bad).1
    simp [visit,close] at eq
  exact ok

theorem Deferred.expand (h : Deferred W c a (visit u::p)) (m : Miss W c a u) :
    Deferred W c a (fork W.g u p) := by
  intro q v t eq
  obtain ⟨x,rfl,ex⟩ := visit_split eq
  obtain ⟨y,rfl,ey⟩ := visit_split ex
  rcases List.cons_eq_append_iff.mp ey with ⟨rfl,done⟩|⟨r,rfl,e⟩
  · have id : v = u := congrArg Prod.snd (List.cons.inj done).1
    subst v
    exact m.newGuard
  exact m.preserve (h (visit u::r) v t (by rw [e,List.cons_append]))

theorem Frontier.expand (h : Frontier W c a (visit u::p)) (m : Miss W c a u) :
    Frontier W c a (fork W.g u p) := by
  refine ⟨?_,h.deferred.expand m,fun i => (h.exact i).trans (m.fork p i).symm⟩
  intro e he nz
  simp only [fork,List.mem_cons] at he
  rcases he with rfl|rfl|rfl|mem
  · exact W.shape.target _ m.valid _ ⟨nz,.inl rfl⟩
  · exact W.shape.target _ m.valid _ ⟨nz,.inr rfl⟩
  · exact m.valid
  exact h.nodes _ (.tail _ mem) nz

end GMP.Near.Union
