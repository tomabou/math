import FastLDMI.Window.Canopy.Before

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
theorem relabel (p : Lens (· ∈ C) x o) (a : i ∈ C) :
    Crown.part C o.m i = Crown.part C x.m i :=
  Crown.same_parts (fun _ i _ j => by rw [p.names _ i,p.names _ j]) a

theorem ranked (p : Lens (· ∈ C) x o) (a : Crown.Ranked order C x.m h x.q f)
    (j : h ∈ C) : Crown.Ranked order C o.m h o.q f := by
  obtain ⟨H,u,b⟩ := a.tail
  refine ⟨⟨H,u.relabel (fun _ i _ j => by rw [p.names _ i,p.names _ j]),b⟩,?_⟩
  intro i y z d
  rw [p.price _ y,p.price _ j] at d
  exact a.last i y z d

theorem cells (p : Lens (· ∈ C) x o) (a : x.B = remainder x.m X) :
    Tier.Trial.EqualOn (· ∈ C) o.B (remainder o.m X) := by
  intro i j z r
  rw [p.cells i j z r,a]
  simp [remainder,Tier.Sectional.diagonal,p.names _ z,p.names _ r]

theorem light (a : Closed m (· ∈ C)) (p : i ∈ C) (s : Crown.Major C m H) :
    Crown.Whole (cut m i) (C \ H) :=
  s.whole (inside_group a p) (fun _ p _ q => (mem_cut.mp p).trans (mem_cut.mp q).symm)

theorem child_clipped (a : After n Y R x order X i d) (p : i ∈ C)
    (r : ∀ i, x.m (x.m i) = x.m i) (q : Closed x.m (· ∈ C)) (s : Lens (· ∈ C) x o) :
    Tier.Clipped n Y (Arbor.region (· ∈ C) o.m (o.m i)) (o.m i) (o.nodes (o.m i)) := by
  rw [s.area p,s.names _ p,s.node _ ((q (r i)).mpr p),closed_clan q p]
  exact a.clipped

theorem child_deep (a : After n Y R x order X i d) (p : i ∈ C) (y : R i)
    (r : ∀ i, x.m (x.m i) = x.m i) (q : Closed x.m (· ∈ C)) (s : Lens (· ∈ C) x o)
    (t : Crown.Major C x.m H) :
    Deep Y (OrderTape.sortBy (C \ H) order) d (Crown.part C o.m i) (o.m i) (o.nodes (o.m i)) X := by
  rw [relabel s p,s.names _ p,s.node _ ((q (r i)).mpr p),← as_part q p]
  exact (a.depth y).reorder (light q p t)

theorem raw_inv (w : f h = 1) (X : Matrix V V K) :
    (fan h f)ᵀ * Table.inBasis (fan h f) X * fan h f = X := by
  have t : (fan h f)ᵀ * ((fan h f)⁻¹)ᵀ = 1 := by
    rw [←transpose_mul,nonsing_inv_mul _ (fan_unit w),transpose_one]
  rw [Table.inBasis,← Matrix.mul_assoc,← Matrix.mul_assoc,t,Matrix.one_mul,Matrix.mul_assoc,
    nonsing_inv_mul _ (fan_unit w),Matrix.mul_one]

end Canopy

end
end FastLDMI.Gliding
