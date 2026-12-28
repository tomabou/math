import GMP.Capped.Adapter
import GMP.Outer.Laws

/-!
# Table, probe and search laws for the J3 adapter

The backend still receives the same four scalar fields. The
initial length and the two regime identifiers are unchanged.
The work of reducing the cap is paid by the enclosing program.
-/

namespace GMP.Capped

open GMP.Driver UMP
open GMP.Outer (Backend board response spanLength Short rate one_rate search_rate)

variable {n m c k : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}
variable {s : Selection m}

structure Laws (p : Backend) (G : Instance (Fin n) (Fin m)) (c : ℕ) (C : ℝ) : Prop where
  vertices : 0 < n
  labels : 0 < m
  nonnegative : 0 ≤ C
  table : ∀ k s, Short n k → Lower G.matrix s (Driver.dist k) →
    let call := p.table.run (params n (Driver.dist k),board G s)
    ∃ o : Outcome m,
      TableLaw G.matrix (Policy.K n k) (Capped.cap n k) k s o ∧
      call.1 = (board G o.chosen,o.entry.full) ∧
      (call.2 : ℝ) ≤ C * rate n m c (Driver.dist k)
  probe : ∀ k s, Short n k → Lower G.matrix s (Driver.dist k) →
    let call := p.probe.run (Driver.dist k,board G s)
    call.1.1 = board G s ∧ (call.1.2 = true ↔ Hit G.matrix k s) ∧
    (call.2 : ℝ) ≤ C * Time.search n m (Driver.dist k)
  next : ∀ s, Lower G.matrix s (Nat.sqrt n + 1) →
    let call := p.next.run (board G s)
    ∃ r, NextSpec G.matrix s r ∧ call.1 = response G s r ∧
      (call.2 : ℝ) ≤ C * Time.search n m (spanLength n s r)

structure VisitLaw (G : Instance (Fin n) (Fin m)) (k : ℕ) (s : Selection m)
    (o : Outcome m) (stop : Bool) : Prop where
  table : TableLaw G.matrix (Policy.K n k) (Capped.cap n k) k s o
  progress : stop = false → 0 < o.entry.wins
  advance : stop = true → Lower G.matrix o.chosen (Driver.dist (k+1))

theorem Laws.visit (h : Laws p G c C) (range : Short n k) (hs : Lower G.matrix s (Driver.dist k)) :
    let z := Outer.visit (wrap p) (Outer.params n (Driver.dist k)) (board G s)
    ∃ o stop, VisitLaw G k s o stop ∧ z.1 = (board G o.chosen,stop) ∧
      (z.2 : ℝ) + 3 ≤ (2*(C+9)+8) * rate n m c (Driver.dist k) := by
  obtain ⟨o,law,out,base⟩ := h.table k s range hs
  obtain ⟨same,charge⟩ := table_spec p n (Driver.dist k) (board G s) rfl
  have one := one_rate h.vertices h.labels c (Driver.dist k)
  have hC := h.nonnegative
  have extra : 0 ≤ C * rate n m c (Driver.dist k) :=
    mul_nonneg hC (zero_le_one.trans one)
  have wrapped : (((wrap p).table.run (Outer.params n (Driver.dist k),board G s)).2 : ℝ) ≤
      C * rate n m c (Driver.dist k) + 9 := by
    refine (Nat.cast_le.mpr charge).trans ?_
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add_left base _
  have lower := law.move.lower hs
  rw [Outer.visit,Cost.bind,same,out,
    show (Outer.params n (Driver.dist k)).1 = Driver.dist k from rfl]
  cases full : o.entry.full with
  | true =>
    rw [Outer.after_full]
    refine ⟨o,false,⟨law,?_,by simp⟩,rfl,?_⟩
    · intro _
      rw [law.reached full]
      exact cap_pos range.2
    · dsimp only
      push_cast
      linarith only [wrapped,one,extra]
  | false =>
    obtain ⟨back,test,probe⟩ := h.probe k o.chosen range lower
    have bound := probe.trans (mul_le_mul_of_nonneg_left (search_rate n m c (Driver.dist k)) hC)
    have eq : (wrap p).probe = p.probe := rfl
    rw [Outer.after_probe,eq,back]
    refine ⟨o,_,⟨law,?_,?_⟩,rfl,?_⟩
    · intro yes
      obtain ⟨v,hv,len⟩ := test.mp (by simpa using yes)
      have residual := law.residual full 1 v (Tight.of_gain hv len)
      by_contra ne
      rw [Nat.eq_zero_of_not_pos ne,zero_mul] at residual
      omega
    · intro no
      apply lower.advance
      intro hit
      rw [test.mpr hit] at no
      contradiction
    · dsimp only
      push_cast
      linarith only [wrapped,bound,one]

end GMP.Capped
