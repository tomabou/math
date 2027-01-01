import FastLDMI.Blocking.Pipe.Scalar.Pulse

/-! Replay transitions compose. Local witnesses are preserved under later scans, and every newly confirmed column stays fixed. -/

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

theorem Same.refl (x : Pulse n) (i : Fin n) : Same x x i :=
  ⟨Iff.rfl,Iff.rfl,rfl,rfl⟩

theorem Same.trans (a : Same x₀ x₁ u) (b : Same x₁ x₂ u) : Same x₀ x₂ u :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,a.2.2.2.trans b.2.2.2⟩

theorem Confirm.same (h : Confirm A R χ x₀ u) (d : Same x₀ x₁ u) :
    Confirm A R χ x₁ u := by
  unfold Confirm
  rw [←d.2.2.1,←d.2.2.2]
  exact h

theorem Shift.refl (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (x : Pulse n) : Shift A R χ x x :=
  ⟨Subset.rfl,Subset.rfl,fun _ => le_rfl,fun _ _ _ y => y,
    fun _ _ => Same.refl ..,fun _ v t => (t v).elim⟩

theorem Shift.trans (a : Shift A R χ x₀ x₁) (b : Shift A R χ x₁ x₂) :
    Shift A R χ x₀ x₂ := by
  refine ⟨b.live.trans a.live,b.ask.trans a.ask,fun i => (b.lower i).trans (a.lower i),
    fun i j t y => b.covers i j t (a.covers i j t y),?_,?_⟩
  · exact fun i d => (a.same i d).trans (b.same i (fun h => d (a.ask h)))
  intro i y t
  by_cases h : i ∈ x₁.ask
  · exact b.close i h t
  exact (a.close i y h).same (b.same _ h)

theorem Shift.vol (a : Shift A R χ x₀ x₁) (s : Finset (Fin n)) :
    volume s x₁.pos ≤ volume s x₀.pos := sum_le_sum (fun i _ => a.lower i)

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
