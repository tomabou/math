import FastLDMI.Blocking.Pipe.Scalar.Ballot

/-! A replayed column retains exactly the highest currently possible predecessor or a zero cursor. The two masks distinguish a crossing that has not yet been queried. -/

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

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

structure Spoken (A : Readout n I K) (D : Finset (Fin n)) (θ : CursorMap n)
    (x y : Pulse n) (i : Fin n) : Prop where
  away : ∀ j, j ≠ i → Same x y j
  lower : y.pos i ≤ x.pos i
  covers : ∀ j, A.yes x.live i j → j.val < x.pos i → j.val < y.pos i
  miss : y.pos i = 0 →
    (i ∈ y.ask ↔ i ∉ D) ∧ (i ∈ y.live ↔ i ∉ D ∨ θ i ≠ 0) ∧
    (i ∈ D → y.cross i = θ i)
  hit : y.pos i ≠ 0 → i ∈ y.live ∧
    ∃ j, A.yes x.live i j ∧ y.pos i = j.val + 1 ∧ (i ∈ y.ask ↔ j ∈ x.ask)

theorem spoken (g : Search A x₀.live u 0 (x₀.pos u) c a₀) :
    Spoken A D θ x₀ (submit x₀ D θ u a₀) u := by
  refine ⟨fun j d => same_record d,?_,?_,?_,?_⟩
  · simpa only [submit,record,Function.update_self] using g.before
  · simpa only [submit,record,Function.update_self] using g.covers
  · simp only [submit,record,Function.update_self]
    intro p
    have e := (zero_full g).2 p
    by_cases z : u ∈ D <;> simp [mark,e,z]
  simp only [submit,record,Function.update_self]
  intro p
  cases e : a₀.dest with
  | none => exact (p ((zero_full g).1 e)).elim
  | some j =>
    obtain ⟨d,a⟩ := g.points _ e
    simp only [bitWrite_self,mark,decide_eq_true_eq,true_and]
    exact ⟨j,d,a,Iff.rfl⟩

theorem ballot_yes (g : Below x₀.pos) (d : u ∈ L) :
    Spoken A D θ x₀ (ballot A L D θ u x₀).value u := by
  rw [ballot,if_pos d]
  exact spoken (search_ok (le_trans (g u) u.isLt.le))

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
