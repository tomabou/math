import FastLDMI.Tier.Route.Fees
import FastLDMI.Tier.Sectional.Cover

/-! # The scalar and parity conditions at the exposed partition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}


namespace Locus
variable (z : Locus policy F)

theorem bottom_balanced (d : BalancedBy (z.group e 0) D) : Balanced e F D := by
  intro α
  exact d.closed (fun _ _ t => z.closed t (Nat.zero_le α.val))

theorem choose (b : Alt B) (u : Respects (-(z.stage k).q) (z.stage k).q B)
    (a : X = Trial.overlay (result r e F B) (z.stored e)) (p : BalancedBy (z.group e 0) D)
    (s : Shows (rootmap z e B * graph D 0) ∅)
    (c : cost (z.prices e 0) D ≤ debits F k) : Candidate z r e B X D := by
  have m := z.bottom_balanced p
  have l := z.optimum e m b u s
  exact ⟨a,b,u,m,(z.optimal_iff ..).mpr (le_antisymm c l),s⟩

end Locus

end
end FastLDMI.Tier.Route
