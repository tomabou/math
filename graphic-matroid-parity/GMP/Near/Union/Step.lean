import GMP.Near.Union.Tick

/-!
# The stack invariant and amortized step count

Let P denote the cache credit, L the stack length, and F the number
of pending closures. On every step except a successful return the
quantity 3P + L - 3F drops by at least one. This counts visits to
null children as well as all immediate failures.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost

variable {E : Type}

structure Running (W : World E) (c : Call) (p : Work) (s : Machine E) : Prop where
  valid : W.valid s.1.1.1
  stored : Stored W s.1.1.2
  frontier : Frontier W c s.1.1.2 p
  stack : Stack s.1.2 s.2.1 p
  zero : s.2.2 = 0

structure Finished (W : World E) (c : Call) (s : Machine E) : Prop where
  valid : W.valid s.1.1.1
  stored : Stored W s.1.1.2
  answer : W.Answer c s.2.2

def Decreases (p q : Work) (a a' : Cache) :=
  3*credit a' + q.length + 3*active p + 1 ≤ 3*credit a + p.length + 3*active q

def Progress (W : World E) (c : Call) (p : Work) (s : Machine E) (y : Output E) :=
  (y.2 = true ∧ y.1.2.2 ≠ 0 ∧ Finished W c y.1 ∧ credit y.1.1.1.2 ≤ credit s.1.1.2) ∨
    ∃ q, Running W c q y.1 ∧ (y.2 = true ↔ q = []) ∧ Decreases p q s.1.1.2 y.1.1.1.2

def Paid (W : World E) (c : Call) (A : ℕ) (p : Work) (s : Machine E) (y : Run (Output E)) :=
  Progress W c p s y.1 ∧ y.2+3+W.bank y.1.1.1.1.1 ≤ A+W.bank s.1.1.1

variable {W : World E} {c : Call} {p q : Work} {u ptr : ℕ} {a : Cache}
    {s : Machine E} {e e' : E} {t : Buffer} {b : Backend E} {H C : ℕ}

theorem Running.end_of_stack (h : Running W c [] s) : Finished W c s :=
  ⟨h.valid,h.stored,by rw [h.zero]; exact h.frontier.none⟩

theorem Running.skip (h : Running W c (visit u::p) (state e a t ptr 0))
    (next : Frontier W c a p) :
    Progress W c (visit u::p) (state e a t ptr 0) (drop e a t (peek t ptr).1) := by
  have chain : Stack t (peek t ptr).1 p := h.stack.top.2
  refine .inr ⟨p,⟨h.valid,h.stored,next,chain,rfl⟩,?_,?_⟩
  · simpa only [drop,decide_eq_true_eq] using chain.empty
  simp [Decreases,active_visit,drop,state]

theorem Running.retire (h : Running W c (close u::p) (state e a t ptr 0))
    (hc : W.Legal c) :
    Progress W c (close u::p) (state e a t ptr 0)
      (drop e (mark W.g a c.1 c.2.2 u) t (peek t ptr).1) := by
  have chain : Stack t (peek t ptr).1 p := h.stack.top.2
  obtain ⟨stored,less⟩ := h.frontier.commit h.stored hc
  refine .inr ⟨p,⟨h.valid,stored,h.frontier.retire,chain,rfl⟩,?_,?_⟩
  · simpa only [drop,decide_eq_true_eq] using chain.empty
  simp only [Decreases,active_close,drop,state,List.length_cons]
  simp only [state] at less
  omega

theorem Running.descend (h : Running W c (visit u::p) (state e a t ptr 0))
    (ok : W.valid e') (m : Miss W c a u) :
    Progress W c (visit u::p) (state e a t ptr 0)
      (Union.descend e' a t (peek t ptr).1 W.g u) := by
  have chain : Stack t (peek t ptr).1 p := h.stack.top.2
  refine .inr ⟨fork W.g u p,⟨ok,h.stored,h.frontier.expand m,chain.fork _ _,rfl⟩,?_,?_⟩
  · simp [Union.descend,fork]
  simp only [Decreases,active_visit,Union.descend,state,fork,List.length_cons,
    active_close]
  omega

theorem Running.hit (h : Running W c (visit u::p) (state e a t ptr 0)) (ok : W.valid e')
    (hu : Valid (count W.g) u) (r : ℕ) (nz : r ≠ 0) (ans : Result (W.At (c.1,u,c.2.2)) r) :
    Progress W c (visit u::p) (state e a t ptr 0) (Union.hit e' a t r) :=
  .inl ⟨rfl,nz,⟨ok,h.stored,h.frontier.success hu r nz ans⟩,le_rfl⟩

end GMP.Near.Union
