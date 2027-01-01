import FastLDMI.TS2.Glue.Base
import FastLDMI.Global.Finder.Board
import FastLDMI.Global.Finder.Purity
import FastLDMI.Numeric.Dispatch.Weights
import FastLDMI.TS2.Recursive.History

/-! # Small-star weighted responses for the compressed root computation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder.Tied
open Polar Bundle Arms Arbor Numeric.Dispatch TS2.Recursive Scaling
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {a N γ c hstar h : ℕ}

abbrev Process (V K : Type) (a : ℕ) :=
  Task ((V → V) × V × Fin a × Twig V K × (Fin a → V)) (Record (Fin a) K)

def due (N γ c a : ℕ) :=
  γ * ((a+1)*N + (a+1)^2 * root (a+1) *
    (root (root (root (a+1))) + c))

def history (K : Type) [Field K] (N hstar h c : ℕ) :=
  ∀ i, i ≤ 12 * hstar → ∃ p : Logger i K, Logging p N h (c * (i+1)^2 * root (i+1))

structure Verified (p : Process V K a) (N γ c : ℕ) : Prop where
  det : Task.Deterministic p
  run : ∀ {P : Input V K} {C : V → Prop} {h : V} {q : V → ℤ} {L : Matrix V V K}
      {t : Twig V K} {e : Fin a → V} {k : Fin a},
    Alt P.mat → Honest P → Real P C h q L t → Span C e → e k = h →
    (∀ i, C i → P.mate i ≠ i) →
    ∃ u, Task.Under p (P.mate,h,k,t,e) u (due N γ c a) ∧
      u.indices = univ ∧ (∃ b : Board k u, b.exact (P.tile e q L) (· ⊆ univ)) ∧
      (∀ i, u.height i ≤ (u.pick i).card) ∧
      (∃ Y : Badge.Info V K, Y.read e = u ∧ TS2.Glue.Done P C h q L Y)

end
end FastLDMI.Global.Finder.Tied
