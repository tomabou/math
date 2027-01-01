import FastLDMI.Window.Cruise.Quiet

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

/-- Unit step preserving the current partition, including all old branch labels. -/
theorem Glide.outside (p : Glide P Y t c θ x L a f) :
    (cruise x.m a f).outer x.B = (cruise x.m a f).transformed x.B := by
  have h : (cruise x.m a f).inside x.B = 0 := by
    ext i j
    rw [Decision.inside,of_apply,zero_apply]
    split
    · by_contra n
      exact p.motion.old.border i j trivial trivial n (by grind [cruise])
    rfl
  rw [p.plan.shape.outer_eq,h,sub_zero]

theorem Glide.advance (p : Glide P Y t c θ x L a f)
    (e : Quiet (stage P.mate x (cruise x.m a f) 1)) :
    move P.mate x (cruise x.m a f) 1 =
      ⟨⟨x.m,prices x.m a x.q 1,(cruise x.m a f).transformed x.B⟩,
       node P.mate x (cruise x.m a f) 1⟩ := by
  rw [move,(Quiet.working p.motion e).release_eq (Patch.pending p.motion)]
  rw [compose,stage,rename_eq,next_price,p.outside]

theorem Route.next (p : Route P Y t c θ x a f l y M)
    (u₁ : l < θ) (v₁ : event x a f l)
    (e : Quiet (stage P.mate y (cruise y.m a (instant x.m x.q f l)) 1)) :
    let g := cruise y.m a (instant x.m x.q f l)
    Route P Y t c θ x a f (l+1) (move P.mate y g 1) (Tier.moved P.mate y M g 1) := by
  have k := p.step u₁ v₁
  refine ⟨p.flow,p.chosen,?_,?_,?_,?_⟩
  · rw [← sub_sub,← sub_sub]
    exact k.next
  · rw [k.advance e];exact p.names
  · rw [k.advance e]
    change prices y.m a y.q 1 = _
    rw [p.names,p.pricesEq]
    ext; simp [prices];ring
  rw [k.advance e];exact p.updated

end Cruise

end
end FastLDMI.Gliding
