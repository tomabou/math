import FastLDMI.Tier.Readings.Finish

/-! # Serving all prices for the lower forest -/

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

open Tail Panel

variable {T₁ I : Type} [DecidableEq T₁] [Fintype T₁] [DecidableEq I] [Fintype I]
    {cfg : Solver T₁ I K} {d₀ γ κ δ' κ₀ : ℕ} {loc : Site T₁ I K}
    {alg : Gliding.Weak.Algorithm (Axes T₁ I) K}
    {patch : FastLDMI.Small.Patch (Axes T₁ I) (Axes T₁ I ⊕ Axes T₁ I) K}
    [DecidableEq K]

def pricer (cfg : Solver T₁ I K) (alg : Gliding.Weak.Algorithm (Axes T₁ I) K)
    (patch : FastLDMI.Small.Patch (Axes T₁ I) (Axes T₁ I ⊕ Axes T₁ I) K) : Pricer T₁ I K :=
  Tiny.price cfg (algorithm cfg.both cfg.fast alg patch)

theorem repairs (c : Tail.Ready cfg n d₀ γ)
    (svc : Gliding.Weak.Service n κ alg)
    (localSvc : FastLDMI.Small.Service n cfg.threshold 4 δ' patch)
    (r₁ : 100*(Balance.depth n+1) ≤ R)
    (room : Fintype.card I + Fintype.card I ≤ Fintype.card T₁)
    (x : Tiny.Strong loc)
    (budget : Tiny.tariff (overhead γ κ δ' n) n cfg.threshold ≤ κ₀)
    (base : 300*Tail.unit cfg γ n ≤ κ₀) :
    Repairs cfg (pricer cfg alg patch) γ n κ₀ R loc := by
  obtain ⟨_,_,_,_,_,d⟩ := c.certified
  exact Tiny.repairs c room
    (serves c.dimension d.provision.rates d.provision.kernels svc localSvc r₁)
    x budget base
end
end FastLDMI.Tier.Readings
