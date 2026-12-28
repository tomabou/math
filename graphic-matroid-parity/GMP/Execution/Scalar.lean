import GMP.Execution.Code

/-!
# Scalar execution and the fixed-record calculation

Every fixed-record procedure has finite code with explicit views,
transfers and formats. Conversely every code tree has a certified
fixed-record interpretation. The executions choose the same
branches and visit the same loop states, even at an early exit.
-/

namespace GMP.Execution.Code

open GMP.Cost ScalarTrace

variable {F X Y : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem realize (p : Procedure F X Y) : ∃ c : Code F X Y, c.base = p := by
  induction p with
  | value h =>
    obtain ⟨x,rfl⟩ := Transfer.realize h
    exact ⟨.value x,rfl⟩
  | observe t =>
    obtain ⟨s,rfl⟩ := ScalarTerm.realize t
    exact ⟨.observe s,rfl⟩
  | input h _ l =>
    obtain ⟨x,rfl⟩ := Transfer.realize h
    obtain ⟨p,rfl⟩ := l
    exact ⟨.input x p,rfl⟩
  | output _ h l =>
    obtain ⟨x,rfl⟩ := Transfer.realize h
    obtain ⟨p,rfl⟩ := l
    exact ⟨.output p x,rfl⟩
  | frame _ l =>
    obtain ⟨p,rfl⟩ := l
    exact ⟨.frame p,rfl⟩
  | branch t _ _ l r =>
    obtain ⟨s,rfl⟩ := ScalarTerm.realize t
    obtain ⟨p,rfl⟩ := l
    obtain ⟨q,rfl⟩ := r
    exact ⟨.branch s p q,rfl⟩
  | bind t _ l =>
    obtain ⟨s,rfl⟩ := ScalarTerm.realize t
    obtain ⟨p,rfl⟩ := l
    exact ⟨.bind s p,rfl⟩
  | invoke h hv _ _ l r =>
    obtain ⟨d⟩ := readable h false
    obtain ⟨v,rfl⟩ := ReadView.realize hv
    obtain ⟨p,rfl⟩ := l
    obtain ⟨q,rfl⟩ := r
    exact ⟨.invoke d v p q,rfl⟩
  | pipe _ _ l r =>
    obtain ⟨p,rfl⟩ := l
    obtain ⟨q,rfl⟩ := r
    exact ⟨.pipe p q,rfl⟩
  | alloc h hn hv =>
    obtain ⟨d⟩ := readable h false
    obtain ⟨n,rfl⟩ := ReadView.realize hn
    obtain ⟨v,rfl⟩ := ReadView.realize hv
    exact ⟨.alloc d n v,rfl⟩
  | extend h hn hv =>
    obtain ⟨d⟩ := readable h false
    obtain ⟨n,rfl⟩ := ReadView.realize hn
    obtain ⟨v,rfl⟩ := ReadView.realize hv
    exact ⟨.extend d n v,rfl⟩
  | update h ha hi hv =>
    obtain ⟨d⟩ := readable h false
    obtain ⟨a,rfl⟩ := Transfer.realize ha
    obtain ⟨i,rfl⟩ := ReadView.realize hi
    obtain ⟨v,rfl⟩ := ReadView.realize hv
    exact ⟨.update d a i v,rfl⟩
  | store h ha hi hv =>
    obtain ⟨d⟩ := readable h false
    obtain ⟨a,rfl⟩ := Transfer.realize ha
    obtain ⟨i,rfl⟩ := ReadView.realize hi
    obtain ⟨v,rfl⟩ := ReadView.realize hv
    exact ⟨.store d a i v,rfl⟩
  | reserve => exact ⟨.reserve,rfl⟩
  | sparseWrite => exact ⟨.sparseWrite,rfl⟩
  | fresh h =>
    obtain ⟨c⟩ := movable h
    exact ⟨.fresh c,rfl⟩
  | append h =>
    obtain ⟨c⟩ := movable h
    exact ⟨.append c,rfl⟩
  | exchange h =>
    obtain ⟨c⟩ := movable h
    exact ⟨.exchange c,rfl⟩
  | loop hn _ l =>
    obtain ⟨n,rfl⟩ := ReadView.realize hn
    obtain ⟨p,rfl⟩ := l
    exact ⟨.loop n p,rfl⟩
  | untilFlag hn _ l =>
    obtain ⟨n,rfl⟩ := ReadView.realize hn
    obtain ⟨p,rfl⟩ := l
    exact ⟨.untilFlag n p,rfl⟩

theorem same (p : Code F X Y) : Same p.base.eval p.eval := by
  induction p with
  | value | reserve | sparseWrite | fresh => exact Same.refl _
  | observe t => exact t.same
  | input v _ h => exact h.input v.run
  | output _ v h => exact h.after (fun _ => v.run)
  | frame _ h => exact h.frame
  | branch t _ _ l r => exact t.same.branch l r
  | bind t _ h => exact t.same.bind h
  | invoke _ v _ _ h k => exact (h.input v.run).bind k
  | pipe _ _ h k => exact h.pipe k
  | alloc d n v =>
    exact ⟨_,d.positive,fun x => fillCells_le d (v.run x) (n.run x)⟩
  | extend d n v =>
    have h : Same (fun x => fill (v.run x) (n.run x))
        (fun x => fillCells d (v.run x) (n.run x)) :=
      ⟨_,d.positive,fun x => fillCells_le d (v.run x) (n.run x)⟩
    exact h.after (fun x => Prod.mk x)
  | update d a i v =>
    have h : Same (fun x => op .store ((a.run x).2.setIfInBounds (i.run x) (v.run x)))
        (fun x => ScalarTrace.set d (a.run x).2 (i.run x) (v.run x)) :=
      ⟨_,d.positive,fun x => set_le d (a.run x).2 (i.run x) (v.run x)⟩
    exact h.after (fun x => Prod.mk (a.run x).1)
  | store d a i v =>
    exact ⟨_,d.positive,fun x => set_le d (a.run x) (i.run x) (v.run x)⟩
  | append d => exact extend_same d
  | exchange d => exact replace_same d
  | loop n _ h => exact h.loop n.run
  | untilFlag n _ h => exact h.untilFlag n.run

theorem scalar_spec (p : Code F X Y) :
    ∃ K : ℕ, 0 < K ∧ ∀ x, (p.eval x).1 = (p.base.eval x).1 ∧
      (p.base.eval x).2.length ≤ (p.eval x).2.length ∧
      (p.eval x).2.length ≤ K*(p.base.eval x).2.length := by
  obtain ⟨K,pos,h⟩ := p.same
  exact ⟨K,pos,fun x => ⟨(h x).result,(h x).lower,(h x).upper⟩⟩

/-- Ignoring the multiplicity of accesses is unnecessary. Each access
has its own contiguous block of one to K events of the same kind. -/
theorem ordered (p : Code F X Y) :
    ∃ K : ℕ, 0 < K ∧ ∀ x, (p.eval x).1 = (p.base.eval x).1 ∧
      Expands K (p.base.eval x).2 (p.eval x).2 := by
  obtain ⟨K,pos,h⟩ := p.same
  exact ⟨K,pos,fun x => ⟨(h x).result,(h x).events⟩⟩

/-- Every original operation occurs in order. Removing loads and
stores leaves exactly the same list in the two executions. -/
theorem operation_order (p : Code F X Y) (x : X) :
    (p.base.eval x).2.Sublist (p.eval x).2 ∧
      (p.eval x).2.filter internal = (p.base.eval x).2.filter internal := by
  obtain ⟨_,_,h⟩ := p.ordered
  exact ⟨(h x).2.sublist,(h x).2.filter⟩

end GMP.Execution.Code
