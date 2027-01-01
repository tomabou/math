import FastLDMI.Window.Cruise.Row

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


theorem revise_pair (h : x.nodes (x.m i) = .pair A B)
    (s₀ : x.m j = x.m i) (f₁ : V → K) :
    revise P.mate y (cruise y.m a f₁) i j =
    revise P.mate x (cruise x.m a (f₁+f)) i j := by
  obtain ⟨w,n⟩ := e.pair h
  have ka := e.same (w.trans (e.fixed i).symm)
  by_cases p : x.m i = i
  · rw [p] at w n h s₀ ka
    have y₀ := congrArg a p
    have h₀ := e.cache
    have t : x.m (P.mate i) ≠ P.mate i := fun z => n (w.symm.trans z)
    rw [revise,revise,of_apply,of_apply,e.names,p,h]
    cases r : a i with
    | full =>
      simp only [e.leaf h r,if_pos rfl]
      rw [Patch.leaf_cell h₀ h p p s₀,Patch.leaf_cell h₀ h p w s₀]
      have v : a (P.mate i) = .full := ka.trans r
      simp only [revise,of_apply,w,p,h,if_pos rfl,if_neg n,cruise,v,Pi.add_apply,if_true]
      ring
    | off =>
      simp [e.sleep r,h,cruise,ka,r]
    | pin =>
      simp [e.keep r,h,shorter,cruise,ka,r]
  rw [revise,revise,of_apply,of_apply,e.names,h]
  cases r : a (x.m i) with
  | full =>
    simp only [e.leaf h r,if_neg p]
    rw [Patch.leaf_cell e.cache h (e.fixed _) rfl s₀]
    simp only [revise,of_apply,h,if_neg p]
  | off => simp only [e.sleep r,h,if_neg p]
  | pin => simp only [e.keep r,h,shorter,if_neg p]

end Pattern

end Cruise

end
end FastLDMI.Gliding
