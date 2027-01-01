import FastLDMI.Blocking.Pipe.Scalar.Recheck

/-! The local pointer weight and reserved remote-block credits are persistent across successful updates. A positive local pointer reserves the full number of earlier blocks until its first crossing. -/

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

variable {P : Finset (Fin n)}

def nearMass (p : CursorMap n) :=
  volume univ p + n*(univ.filter (fun i => p i ≠ 0)).card

def stock (steps : ℕ) (p q : CursorMap n) (j : Fin n) :=
  if p j = 0 then q j else steps

def farMass (steps : ℕ) (p q : CursorMap n) := volume univ (stock steps p q)

theorem near_start : weight (start P S p θ) = nearMass p := by
  have e : remaining (start P S p θ) = univ.filter (fun i => p i ≠ 0) := by
    ext;simp [remaining,start,near]
  rw [weight,e];rfl

theorem near_end (d : x₁.ask = ∅) : weight x₁ = nearMass x₁.pos := by
  simp [weight,nearMass,remaining,d]

theorem send_outside (g : Available ω₀ t δ) (d : u ∉ F) :
    (ω₀.send F q).value u = q u := by
  have e : ω₀.slot u ∉ F.image ω₀.slot := by
    intro h
    obtain ⟨j,y,t⟩ := mem_image.mp h
    exact d (ω₀.injective t ▸ y)
  rw [send_eq,Survey.run]
  simp only
  rw [Survey.outside _ (enqueue_ok _ _ _) _ e g.cost,pad_slot]

theorem far_change (g : Available ω₀ t δ) (d : ∀ i ∈ F, p i = 0) :
    farMass ω₀.steps p (ω₀.send F q).value + volume F q =
    farMass ω₀.steps p q + volume F (ω₀.send F q).value := by
  have h (v : CursorMap n) : volume F v = ∑ i, if i ∈ F then v i else 0 := by
    rw [←sum_filter,show univ.filter (fun i => i ∈ F) = F by ext;simp]
    rfl
  rw [h,h,farMass,farMass,volume,volume,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases y : i ∈ F
  · simp [stock,d i y,y,add_comm]
  simp [stock,y,send_outside g y]

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
