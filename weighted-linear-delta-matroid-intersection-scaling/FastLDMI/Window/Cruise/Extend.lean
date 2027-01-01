import FastLDMI.Window.Cruise.Pair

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


theorem revise_else (n : ∀ A B, x.nodes (x.m i) ≠ .pair A B)
    (j : V) (f₁ : V → K) :
    revise P.mate y (cruise y.m a f₁) i j =
    revise P.mate x (cruise x.m a (f₁+f)) i j := by
  rw [revise,revise,of_apply,of_apply,e.names]
  cases h : x.nodes (x.m i) with
  | point => rw [e.points h]
  | pair A B => exact (n A B h).elim
  | fork =>
    rw [e.info,h]
    cases a (x.m i) <;> rfl

theorem leaves (f₁ : V → K) :
    Patch.leaf P.mate y (cruise y.m a f₁) =
    Patch.leaf P.mate x (cruise x.m a (f₁+f)) := by
  ext i j
  simp only [Patch.leaf,of_apply]
  nth_rw 1 [e.names]
  by_cases h : ∃ A B, x.nodes (x.m i) = .pair A B
  · obtain ⟨A,B,h⟩ := h
    have t : x.m (if address x.m j = 0 then x.m i else P.mate (x.m i)) = x.m i := by
      split
      · exact e.fixed _
      exact (e.pair h).1
    simpa only [e.names] using e.revise_pair h t f₁
  push Not at h
  simpa only [e.names] using e.revise_else (i:=i) h
    (if address x.m j = 0 then x.m i else P.mate (x.m i)) f₁

theorem prolong (f₁ : V → K) :
    node P.mate y (cruise y.m a f₁) 1 = knit P.mate x a (f₁+f) f₁ (l+1) := by
  have k : ∀ i, y.m (y.m i) = y.m i := by rw [e.names];exact e.fixed
  funext i
  rw [Patch.node,if_neg (not_many _ _ _ _ k),knit]
  cases n : a i with
  | off => simp [cruise,n,e.sleep n]
  | pin =>
    simp only [cruise,n,e.keep n]
    cases x.nodes i <;> simp [shorter];ring
  | full =>
    simp only [show (cruise y.m a f₁).mode i = Kind.full from n]
    rw [Patch.prolong,e.leaves,e.row,e.info,n]
    cases x.nodes i <;> simp [Grove.prolong,add_assoc]

end Pattern

end Cruise

end
end FastLDMI.Gliding
