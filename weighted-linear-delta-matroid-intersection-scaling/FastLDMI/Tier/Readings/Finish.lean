import FastLDMI.Tier.Readings.Supply

/-! # Deterministic weak repricing including the zero-depth case -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

variable {b₂ b₃ : Desk V K}

variable {ε S T₀' B₀ C₀ : ℝ} {g₀ : MM.Kernels} {γ d₀ κ δ' : ℕ}
    {alg : Gliding.Weak.Algorithm V K}
    {patch : FastLDMI.Small.Patch V (V ⊕ V) K}

variable [DecidableEq K]

def algorithm (v : Axis V) (g : MM.Kernels) (alg : Gliding.Weak.Algorithm V K)
    (patch : FastLDMI.Small.Patch V (V ⊕ V) K) :=
  Balance.edit alg patch v (v.sum v) (issue v g)

def overhead (γ κ δ n : ℕ) := Balance.rate (rate γ) κ δ n

theorem serves (m₀ : Service.Size v.len n m d₀) (c₀ : Service.Currency B₀ C₀ ε n γ)
    (c : MM.Realizes g₀ ε S T₀' B₀ C₀)
    (svc : Gliding.Weak.Service n κ alg)
    (localSvc : FastLDMI.Small.Service n m 4 δ' patch)
    (r₁ : 100*(Balance.depth n+1) ≤ R) (s : ℕ) :
    Tiny.Serves (algorithm v g₀ alg patch) s R (overhead γ κ δ' n) n m :=
  Balance.serves svc localSvc v (v.sum v) (by have := m₀.large;omega) m₀.height r₁
    (supply m₀ c₀ c (by omega))
end
end FastLDMI.Tier.Readings
