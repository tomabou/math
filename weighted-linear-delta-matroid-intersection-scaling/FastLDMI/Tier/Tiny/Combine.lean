import FastLDMI.Tier.Tiny.Repairs

/-! # Separating zero-width local repair from positive-width restoration -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel Tail
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]


variable {alg : Edit (Axes T I) K} {loc : Site T I K} {κ s R₁ : ℕ}
    {L₁ : Polar.Change (Axes T I) K}

variable {ticketCost : ℕ}


variable {patch : FastLDMI.Small.Patch (Axes T I) (Axes T I ⊕ Axes T I) K}
    {rows : Axis (Axes T I ⊕ Axes T I)}

def combine (cfg : Solver T I K) (rows : Axis (Axes T I ⊕ Axes T I))
    (patch : FastLDMI.Small.Patch (Axes T I) (Axes T I ⊕ Axes T I) K)
    (alg : Edit (Axes T I) K) : Edit (Axes T I) K :=
  fun s Y x D J f p q => do
    let zero ← Pulse.le s 0
    test zero (fun _ => thin patch cfg.both rows x D J f p q) (fun _ => alg s Y x D J f p q)

theorem combine_ok (b : Tail.Ready cfg N₀ u' γ)
    (k : FastLDMI.Small.Service N₀ cfg.threshold 4 n patch)
    (budget : 800+5*n ≤ ticketCost)
    (a : ∀ s, 0 < s → Serves alg s R₁ ticketCost N₀ cfg.threshold) (s : ℕ) :
    Serves (combine cfg rows patch alg) s R₁ (ticketCost+6) N₀ cfg.threshold := by
  intro P Q Y x L D J g
  have v : cfg.both.len ≤ N₀ := by have := b.dimension.large; omega
  have h : rows.len ≤ 3*N₀ := by
    rw [rows.length_eq,Fintype.card_sum,← cfg.both.length_eq]; omega
  have e : 3+1+(2+Tiny.bill ticketCost N₀ cfg.threshold R₁ s D.card) ≤
      Tiny.bill (ticketCost+6) N₀ cfg.threshold R₁ s D.card := by
    unfold Tiny.bill
    have w := Nat.mul_le_mul (show 1 ≤ (N₀+1)^2 from Nat.succ_le_of_lt (by positivity))
      (show 1 ≤ Dispatch.root (R₁*s) from Dispatch.root_pos _)
    linarith [Nat.zero_le (N₀*cfg.threshold*D.card)]
  unfold combine
  refine Ensures.mono ?_ e
  refine conditional (test:=Pulse.le s 0) (P:=s=0) (t:=3) ?_ le_rfl ?_ ?_
  · simp [Pulse.le]
  · intro d; subst s
    exact thin_serves k v h b.dimension.height b.dimension.high budget g
  intro d
  exact a s (by omega) g

end
end FastLDMI.Tier.Tiny
