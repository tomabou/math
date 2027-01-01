import FastLDMI.Window.Cruise.Pattern

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cruise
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
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}
variable {Q : Matrix V V K} {S : Bed V K} {T₁ : V → Twig V K}
  {f₁ f₂ : V → K}
namespace Pattern
variable (e : Pattern P Y x L a f g l y)
include e


theorem row (f₁ : V → K) :
    Grove.row y (cruise y.m a f₁) =
      Grove.row x (cruise x.m a (lastRow x (f₁+f) f₁)) := by
  ext i
  rw [Grove.row,Grove.row,Prune.old,Prune.old,e.names]
  cases n : a i with
  | off =>
    rw [e.sleep ((e.same (e.fixed i)).trans n)]
    simp [cruise,n]
  | pin =>
    rw [e.keep ((e.same (e.fixed i)).trans n)]
    cases x.nodes (x.m i) <;> simp [cruise,n,shorter]
  | full =>
    have p := (e.same (e.fixed i)).trans n
    rw [e.info,p]
    cases h : x.nodes (x.m i) with
    | point | pair => simp [cruise,n,lastRow,retains,h,Grove.prolong]
    | fork u₂ g₂ =>
      have hv : Prune.old x i = g₂ i := by simp [Prune.old,h]
      by_cases z : x.m i = i
      · simp [cruise,n,lastRow,retains,h,Grove.prolong,Grove.row,z,hv]
      simp [cruise,n,lastRow,retains,h,Grove.prolong,Grove.row,z,hv]
      ring

theorem points (h : x.nodes (x.m i) = .point) : y.nodes (x.m i) = .point := by
  rw [e.info,h]
  cases a (x.m i) <;> rfl

theorem pair (h : x.nodes (x.m i) = .pair A B) :
    x.m (P.mate (x.m i)) = x.m i ∧ x.m i ≠ P.mate (x.m i) := by
  have k := e.cache.stored i trivial
  rw [h] at k
  cases k with
  | pair _ w => exact ⟨((w.two _).mpr (.inr rfl)).2,w.ne⟩

end Pattern

end Cruise

end
end FastLDMI.Gliding
