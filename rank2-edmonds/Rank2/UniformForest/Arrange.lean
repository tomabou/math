import Rank2.UniformForest.Subfamily

/-! The movement ledger in linear total work. Reuse uses at most one
lookup in each of the old and current headers, plus their status bits
and two BFS array reads. The extra roots carry their own simultaneous
dense index and inverse. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

variable {O : Memory m p} {H : Tracks O Y} {S : Finset Y.nodes}
    {i : O.nodes} {j : Y.nodes}

namespace Before

structure Plan (m : ℕ) where
  paid : Vector Bool m
  reuse : Vector Bool m
  extra : Slots.Book m 1

structure Arranged (H : Tracks O Y) (S : Finset Y.nodes) (P : Draft J) (b : Plan m) :
    Prop where
  paid : ∀ i, b.paid.get (atRoot O i) = true ↔ i ∈ H.paid S P
  reuse : ∀ r : P.Nodes, b.reuse.get r.val = true ↔ H.reuse S P r
  extra : Subfamily O (H.extra S P) b.extra

def arrange (s : Before m) : Run (Plan m) :=
  pass (fill fun v => .step (!(s.unpaid v)) 80) fun bank =>
  pass (fill fun v => .step (s.reuse v) 104) fun reuse =>
  pass (Subfamily.build m fun v => .step (s.extra v) 112) fun extra =>
    .step ⟨bank,reuse,extra⟩ 6

variable {s : Before m} (h : s.Correct H S P)
include h

theorem arrange_ok : Post (arrange s) (640*(m+1)) 0 (Arranged H S P) := by
  have h₁ := fill_ok (f:=fun v => Run.step (!(s.unpaid v)) 80) (w:=80) (b:=0)
    (P:=fun v t => t = !(s.unpaid v)) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have h₂ := fill_ok (f:=fun v => Run.step (s.reuse v) 104) (w:=104) (b:=0)
    (P:=fun v t => t=s.reuse v) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have h₃ := Subfamily.built (Y:=O) (S:=H.extra S P) (w:=112)
    (f:=fun v => Run.step (s.extra v) 112) (fun v => ⟨h.extras v,le_rfl,le_rfl⟩)
  refine ⟨⟨fun i => ?_,fun r => ?_,h₃.val⟩,?_,
    max_le h₁.peak (max_le h₂.peak (max_le h₃.peak le_rfl))⟩
  · rw [show (arrange s).val.paid.get (atRoot O i) = !(s.unpaid (atRoot O i)) from h₁.val _]
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h.unpaid,not_not]
  · rw [show (arrange s).val.reuse.get r.val = s.reuse r.val from h₂.val _]
    exact h.reuse_iff r
  · have hw := h₁.work
    have hv := h₂.work
    have hu := h₃.work
    simp only [Subfamily.buildW,Slots.buildW,fillW,arrange,pass,Run.step] at hw hv hu ⊢
    omega

end Before
end Rank2.UniformForest
