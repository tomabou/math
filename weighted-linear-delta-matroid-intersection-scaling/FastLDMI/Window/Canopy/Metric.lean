import FastLDMI.Window.Canopy.Reshape
import FastLDMI.Meter.Mask

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Canopy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' : List V}
open Stability

theorem edge_length (u : Seam (· ∈ C) h l f x z)
    (b : x.nodes h = .fork l g o.toBed o.nodes) (a : Lens (· ∈ C) z o) (i j : V) :
    joint x i j = joint z i j + if i ∈ C ∧ j ∈ C then max 0 l else 0 := by
  by_cases v : i ∈ C
  · by_cases p : j ∈ C
    · have r := (u.closed (u.fixed i)).mpr v
      rw [if_pos ⟨v,p⟩,joint,joint,u.root v,u.root p,if_pos rfl,b,Stability.depth,
        a.names _ v,a.names _ p,a.node _ r,add_comm]
    have t : x.m i ≠ x.m j := fun e => p ((u.sealed e).mp v)
    have t' : z.m i ≠ z.m j := fun e => p ((u.closed e).mp v)
    rw [if_neg (fun r => p r.2),joint,joint,if_neg t,if_neg t',add_zero]
  rw [if_neg (fun r => v r.1),add_zero,joint,joint,u.root_out v]
  have e : x.m i = x.m j ↔ z.m i = z.m j :=
    ⟨fun t => by rw [← u.names _ v,← u.names _ (fun b => v ((u.sealed t).mpr b)),t],fun p => u.aligned p⟩
  exact if_congr e rfl rfl

theorem Reshape.joints (w : Reshape P Y R x y A) (i j : V) :
    joint y i j = joint x i j := by
  induction w with
  | same => rfl
  | edge a _ b _ _ ih =>
    obtain ⟨o,e,p⟩ := b.image
    obtain ⟨g,o',e',p',-⟩ := a.snap
    rw [edge_length b.toSeam e p,edge_length a.toSeam e' p'.symm,ih]

theorem Reshape.shift (w : Reshape P Y R x y A) (C : Finset V) :
    Meter.Shift C x y 0 := fun i _ j _ => by rw [w.joints,add_zero]

end Canopy

end
end FastLDMI.Gliding
