import FastLDMI.Blocking.Pipe.Scalar.RefundStep

/-! The forward redistribution preserves old demands outside the selected parent. Every final obligation is discharged. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

theorem Open.next (a : Open links h p f S r₀) (l : earlier links) (e : ∀ i ∈ S, i < u) :
    Open links h p f (insert u S) (transfer links h p f r₀ u).value := by
  have z : u ∉ S := fun d => lt_irrefl _ (e _ d)
  have g (i) (m : i ∈ S) : i ≠ u := (e _ m).ne
  constructor
  · intro i m
    rcases mem_insert.mp m with rfl|v
    · simpa only [transfer,Function.update_self] using next_le (f:=f) (r₀:=r₀) (u:=i) (links:=links)
    simp only [transfer,Function.update_of_ne (g i v)]
    exact a.receipt _ v
  · intro i m t
    rcases mem_insert.mp m with rfl|v
    · simp only [transfer,Function.update_self,next_null t]
    simp only [transfer,Function.update_of_ne (g i v)]
    exact a.restricted _ v t
  · intro i m
    rcases mem_insert.mp m with rfl|v
    · simp only [transfer,Function.update_self]
    simp only [transfer,Function.update_of_ne (g i v)]
    exact a.remaining _ v
  · intro i m
    rcases mem_insert.mp m with rfl|v
    · simp only [transfer,Function.update_self,defect,flow_early l e,Nat.sub_zero]
    simp only [transfer,defect,Function.update_of_ne (g i v),flow_insert z]
    rw [(release_eq (r₀:=r₀) (u:=u) (f:=f) (links:=links) i).1,a.demand _ v]
    exact Nat.sub_sub ..
  intro i m
  rcases mem_insert.mp m with rfl|v
  · simp only [transfer,Function.update_self,defect,flow_early l e,Nat.add_zero]
  simp only [transfer,defect,Function.update_of_ne (g i v),flow_head z]
  rw [← Nat.add_assoc,Nat.add_right_comm,
    (release_eq (r₀:=r₀) (u:=u) (f:=f) (links:=links) i).2]
  exact a.sent _ v

theorem Open.finish (a : Open links h p f univ r₀) (b : Balanced links h p f) :
    Funded links h p r₀.left := by
  refine ⟨fun i => by rw [a.remaining i (mem_univ _)];exact Nat.sub_le ..,
    r₀.moved,fun i => a.restricted _ (mem_univ _),?_⟩
  intro i
  have v := a.receipt i (mem_univ _)
  have d := a.demand i (mem_univ _)
  have t := a.sent i (mem_univ _)
  simp only [a.remaining i (mem_univ _)]
  unfold defect at d t
  have := b i
  omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
