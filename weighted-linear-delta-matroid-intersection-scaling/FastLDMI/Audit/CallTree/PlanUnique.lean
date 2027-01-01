import FastLDMI.Audit.CallTree.PlanExact

/-! # Single-valuedness of internal executions -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


namespace Plan

/-- Determinism is checked at the invoked task leaves. All branch
decisions and intermediate values are then fixed as well. -/
theorem unique (m : Plan r) (d : m.Stable) {y z : A} {i j : List Piece}
    (p : m.performs y i) (q : m.performs z j) : y = z ∧ i = j := by
  induction m generalizing i j with
  | «calc» a =>
    rw [performs] at p q
    exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
  | invoke op a =>
    rw [performs] at p q
    obtain ⟨e,rfl,rfl⟩ := p
    obtain ⟨f,rfl,rfl⟩ := q
    rw [Stable] at d
    obtain rfl := Paid.unique e f d
    exact ⟨rfl,rfl⟩
  | number u a =>
    rw [performs] at p q
    exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
  | chain a b ih jh =>
    rw [performs] at p q
    rw [Stable] at d
    obtain ⟨x,_,_,e,f,rfl⟩ := p
    obtain ⟨u,_,_,g,h,rfl⟩ := q
    obtain ⟨rfl,rfl⟩ := ih d.1 e g
    obtain ⟨rfl,rfl⟩ := jh x (d.2 x) f h
    exact ⟨rfl,rfl⟩
  | branch v a b ih jh =>
    rw [performs] at p q
    rw [Stable] at d
    obtain ⟨_,e,rfl⟩ := p
    obtain ⟨_,f,rfl⟩ := q
    cases v
    · obtain ⟨rfl,rfl⟩ := jh d.2 e f
      exact ⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := ih d.1 e f
      exact ⟨rfl,rfl⟩
  | decode o a ih =>
    rw [performs] at p q
    rw [Stable] at d
    obtain ⟨x,_,rfl,e,rfl⟩ := p
    obtain ⟨u,_,eq,f,rfl⟩ := q
    obtain rfl := Option.some.inj eq
    obtain ⟨rfl,rfl⟩ := ih x (d x) e f
    exact ⟨rfl,rfl⟩

theorem costs (m : Plan r) (d : m.Stable) {y : A} {t : ℕ} (h : r y t)
    {i : List Piece} (p : m.performs y i) : duration i = t := by
  obtain ⟨j,g,rfl⟩ := m.expand h
  exact congrArg duration (m.unique d p g).2

end Plan

end
end FastLDMI.CallTree
