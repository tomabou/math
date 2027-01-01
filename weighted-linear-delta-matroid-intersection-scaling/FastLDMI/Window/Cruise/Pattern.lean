import FastLDMI.Window.Cruise.Rest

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

def retains (x : Store V K) (i : V) : Bool :=
  match x.nodes (x.m i) with
  | .fork .. => true
  | _ => false

def lastRow (x : Store V K) (f g : V → K) (i : V) :=
  if retains x i then f i else g i

def knit (mate : V → V) (x : Store V K) (a : V → Star.Kind)
    (f g : V → K) (l : ℤ) (i : V) :=
  match a i with
  | .off => x.nodes i
  | .pin => shorter l (x.nodes i)
  | .full => Grove.prolong (Patch.leaf mate x (cruise x.m a f))
      (Grove.row x (cruise x.m a (lastRow x f g))) l (x.nodes i)

theorem first (v₀ : ∀ i, x.m (x.m i) = x.m i)
    (mate : V → V) (a : V → Star.Kind) (f : V → K) :
    node mate x (cruise x.m a f) 1 = knit mate x a f f 1 := by
  have h : lastRow x f f = f := by ext; simp [lastRow]
  funext i
  rw [Patch.node,if_neg (not_many _ _ _ _ v₀),knit,h]
  cases n : a i <;> simp [cruise,n,Patch.prolong]

structure Pattern (P : Tier.Book V K) (Y : Tier.Bin V K) (x : Store V K)
    (L : Polar.Change V K) (a : V → Star.Kind) (f g : V → K) (l : ℤ)
    (y : Store V K) : Prop where
  cache : Tier.Cache P Y All x L
  same : ∀ ⦃i j⦄, x.m i = x.m j → a i = a j
  names : y.m = x.m
  nodes : y.nodes = knit P.mate x a f g l

namespace Pattern
variable (e : Pattern P Y x L a f g l y)
include e

theorem fixed (i : V) : x.m (x.m i) = x.m i := e.cache.fixed _ trivial

theorem info (i : V) :
    y.nodes i =
      match a i with
      | .pin => shorter l (x.nodes i)
      | .off => x.nodes i
      | .full => Grove.prolong (Patch.leaf P.mate x (cruise x.m a f))
          (Grove.row x (cruise x.m a (lastRow x f g))) l (x.nodes i) := by
  rw [e.nodes,knit]
  cases h : a i <;> simp [cruise,h]

theorem branch (w : x.nodes i = .fork u f₁ S T₁) (n : a i = .full) :
    y.nodes i = .fork (u+l) (Grove.row x (cruise x.m a (lastRow x f g))) S T₁ := by
  rw [e.info,n,w];rfl

theorem keep (n : a i = .pin) : y.nodes i = shorter l (x.nodes i) := by
  rw [e.info,n]

theorem sleep (n : a i = .off) : y.nodes i = x.nodes i := by
  rw [e.info,n]

theorem leaf (w : x.nodes i = .pair A B) (n : a i = .full) :
    y.nodes i = .pair (Patch.leaf P.mate x (cruise x.m a f)) B := by
  rw [e.info,n,w];rfl

end Pattern

end Cruise

end
end FastLDMI.Gliding
