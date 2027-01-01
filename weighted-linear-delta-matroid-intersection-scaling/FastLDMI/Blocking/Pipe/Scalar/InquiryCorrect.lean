import FastLDMI.Blocking.Pipe.Scalar.FinalCross

/-! Each charged survey agrees on the queried positions with the same mathematical answer vector. The total vector is used for proofs only. -/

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

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

theorem Available.answers (g : Available ω₀ t δ) : ∃ χ, Answers ω₀ χ := by
  let v := ω₀.table.run univ (fun _ => ω₀.steps) ω₀.steps
  exact ⟨fun i => v.value (ω₀.slot i),fun i =>
    Survey.run_correct g.cost (fun i _ => g.top i) (fun _ _ => le_rfl) _ (mem_univ _)⟩

theorem send_eq (y : Inquiry n N V W K) (F : Finset (Fin n)) (p : CursorMap n) (i : Fin n) :
    (y.send F p).value i =
      (y.table.run (F.image y.slot) (y.padded p) y.steps).value (y.slot i) := by
  simp only [send,jobs_eq,scatter_eq,gather_eq]

theorem send_agrees (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (d : ∀ i ∈ F, χ i ≤ p i) (e : ∀ i ∈ F, p i ≤ ω₀.steps) :
    Agrees F (ω₀.send F p).value χ := by
  have y : ∀ i ∈ F.image ω₀.slot, ω₀.padded p i ≤ ω₀.steps := by
    intro i h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    rw [pad_slot]
    exact e _ m
  intro i h
  have b := Survey.run_correct g.cost (a.upper d) y (ω₀.slot i) (mem_image_of_mem _ h)
  rw [send_eq]
  exact le_antisymm (le_bound b (a i).1) (le_bound (a i) b.1)

theorem fresh_agrees (g : Available ω₀ t δ) (a : Answers ω₀ χ) (F : Finset (Fin n)) :
    Agrees F (ω₀.fresh F).value χ := by
  simp only [fresh,alloc_eq]
  exact send_agrees g a (fun i _ => a.cap g i) (fun _ _ => le_rfl)

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
