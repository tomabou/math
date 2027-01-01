import FastLDMI.Window.Cruise.Pins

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

namespace Route
variable (p : Route P Y t c θ x a f l y M)
    (old : Tier.Cache P Y All x L) (z₀ : y = sailing P.mate x a f l)
include p old z₀

theorem pattern (h : l ≠ 0) : Pattern P Y x L a (through x.m x.q f l)
    (instant x.m x.q f (l-1)) l y :=
  ⟨old,p.flow.same,p.names,by rw [z₀,sailing,if_neg h]⟩

theorem quiet (w : Pins x a (l+1)) : Pins y a 1 := by
  by_cases h : l = 0
  · simpa [h,z₀,sailing] using w
  exact (p.pattern old z₀ h).pin w

theorem node_eq :
    node P.mate y (cruise y.m a (instant x.m x.q f l)) 1 =
      knit P.mate x a (through x.m x.q f (l+1)) (instant x.m x.q f l) (l+1) := by
  rw [p.chosen.sum p.flow]
  by_cases h : l = 0
  · rw [h,p.chosen.zero,add_zero,zero_add]
    have y₁ : y = x := by rw [z₀,h,sailing,if_pos rfl]
    rw [y₁];exact first p.flow.fixed _ _ _
  exact (p.pattern old z₀ h).prolong _

theorem advance (u₁ : l < θ) (v₁ : event x a f l) (w : Pins x a (l+1))
    (s' : 0 ≤ l) :
    move P.mate y (cruise y.m a (instant x.m x.q f l)) 1 =
      sailing P.mate x a f (l+1) := by
  have h := p.step u₁ v₁
  have k := (p.quiet old z₀ w).quiet h
  have e := p.next u₁ v₁ k
  rw [sailing,if_neg (show l+1 ≠ 0 by omega),add_sub_cancel_right]
  have r : (move P.mate y (cruise y.m a (instant x.m x.q f l)) 1).nodes = _ :=
    show _ = knit P.mate x a (through x.m x.q f (l+1)) (instant x.m x.q f l) (l+1) by
      rw [h.advance k];exact p.node_eq old z₀
  have j : ∀ (x : Store V K) m q B c, x.m = m → x.q = q → x.B = B → x.nodes = c → x = ⟨⟨m,q,B⟩,c⟩ :=
    by rintro x _ _ _ _ rfl rfl rfl rfl;rfl
  exact j _ _ _ _ _ e.names e.pricesEq e.table r

end Route

end Cruise

end
end FastLDMI.Gliding
