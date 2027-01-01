import FastLDMI.Window.Load.Pressure

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Load
open Cruise SpanRun Ride Transit Signal
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable {τ τ' : Carry.Ledger V K} {y₀ y₁ : Cab V K}

variable {σ : V → V} {j₀ k₀ : ℤ}

variable {o : Setup P Y x L t c θ} {s₀ : State (H V) K}
    {G : Notebook (H V) K} {p₂ : Keys (H V)} {U : Sheet (H V) K}
    {J₀ : Result (ResultOf V K)} {A₁ : Clerk (H V) K × (H V → Bool)}
    {β : MM.Bank} {ε γ : ℝ} {N : ℕ}

variable {z₂ z₃ : Trace (H V)} {A₀ B₀ : Finset (V × V)}

theorem ordinary {mate : V → V} (z₁ : Trace (H V)) (p : Lowering x D z₂) :
    pressure (move mate x D 1) z₂ ⊆ available x z₁ z₂ := by
  rintro ⟨i,j⟩ h
  obtain ⟨u₀,q₀⟩ := mem.mp h
  have a := (D.step_neg x.m i).mpr ((p.left i).mp u₀)
  have j₀ := D.options x.m j
  apply allows _ u₀
  change 0 < (x.q i + 1 * D.step x.m i) + (x.q j + 1 * D.step x.m j) at q₀
  omega

theorem interior (w : InForce x a t c z₁)
    (p : Route P Y t c θ x a f l y M) (h : 0 ≤ l) :
    pressure y z₁ ⊆ pressure x z₁ := by
  rintro ⟨i,j⟩ m
  obtain ⟨e,u⟩ := mem.mp m
  refine mem.mpr ⟨e,?_⟩
  rw [p.pricesEq] at u
  simp only [prices,(w.live i).mp e,mul_neg_one] at u
  rcases velocity_cases x.m a j with g|g|g <;> rw [g] at u <;> simp at u <;> omega

theorem collision [DecidableEq K] (z₁ : Trace (H V)) (w : Departure x t s P Y L D 1 c θ)
    (e : Quiet (stage P.mate x D 1)) (p : Lowering x D z₂) (l : ℤ) :
    Alarm.passed (move P.mate x D 1) D.mode l ⊆ available x z₁ z₂ := by
  rintro ⟨i,j⟩ h
  obtain ⟨u₀,v₀,a₀⟩ := Alarm.mem.mp (mem_filter.mp h).1
  rw [next_speed w e] at u₀ v₀
  change 0 ≤ (x.q i + 1 * D.step x.m i) + (x.q j + 1 * D.step x.m j) at a₀
  exact allows _ ((p.left i).mpr ((D.step_neg x.m i).mp u₀)) (by omega)

theorem paid (p : Route P Y t c θ x a f l y M) (z₁ : Trace (H V)) :
    Disjoint (pressure y z₁) (Alarm.passed x a l) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨i,j⟩ e z
  have h := (mem.mp e).2
  rw [p.pricesEq] at h
  exact h.not_ge (Alarm.reaches p.flow z)

end Load

end
end FastLDMI.Gliding
