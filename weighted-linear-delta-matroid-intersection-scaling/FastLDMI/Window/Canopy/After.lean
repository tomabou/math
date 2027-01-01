import FastLDMI.Window.Canopy.View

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
  {d₀ d₁ : Board V K} {order order' : List V}variable (u : Stride.Return v b T C H h k l f g z A order order' d₀ d₁)
include u

theorem high_cut (p : i ∈ C) : cut d₁.high.m i = C := by
  ext j; rw [mem_cut,u.join.root p]; exact (u.join.label j).symm

theorem high (a : Peel P Y (· ∈ C) h l f x z) (s : Mirror P Y z d₀.high A)
    (r : ∀ i ∈ C, R i) (p : i ∈ C)
    (t : ∀ i ∈ C, After n Y R d₀.high order d₀.stream.main i d) :
    After n Y R d₁.high order' d₁.stream.main i (d+1) := by
  obtain ⟨o,w,q⟩ := u.join.image
  have l' := s.closed a.closed
  constructor
  · rw [u.join.area p,u.join.root p,w]
    refine .fork (a.regular u.join s) ?_
      (fun i y => child_clipped (t i y) y s.fixed l' q)
    intro _ i p n
    rw [q.price _ p,q.price _ u.fans.right]
    exact u.fans.cap _ p n
  intro _
  rw [high_cut u p,u.join.root p,w]
  refine .fork ⟨u.fans.right,u.fans.valid.unit,u.fans.new_support⟩
    (ranked q u.priority u.fans.right) ?_ ?_
  · rw [u.contact,raw_inv u.fans.valid.unit]
    exact cells q (X:=d₀.stream.main) rfl
  rw [u.contact,raw_inv u.fans.valid.unit,u.sorted]
  exact fun i y => child_deep (t i y) y (r i y) s.fixed l' q u.major

theorem outside_cut (p : i ∉ C) : cut d₁.high.m i = cut d₀.high.m i := by
  ext j
  change (· ∈ cut d₁.high.m i) j ↔ (· ∈ cut d₀.high.m i) j
  rw [as_clan,as_clan,u.join.classes p]

theorem after_sibling (p : i ∉ C) (a : After n Y R d₀.high order d₀.stream.main i d) :
    After n Y R d₁.high order' d₁.stream.main i d := by
  constructor
  · rw [u.join.classes p,u.join.root_out p,u.join.names _ p]
    exact a.clipped
  intro r
  have sep : Disjoint (cut d₀.high.m i) C :=
    disjoint_left.mpr fun _ y z => p ((u.join.closed (mem_cut.mp y)).mp z)
  have m : Crown.Whole (cut d₀.high.m i) (C \ H) := fun _ x _ y =>
    iff_of_false (fun t => disjoint_left.mp sep x (mem_sdiff.mp t).1)
      (fun t => disjoint_left.mp sep y (mem_sdiff.mp t).1)
  rw [outside_cut u p,u.join.root_out p,u.join.names _ p,u.sorted,u.contact]
  exact ((a.depth r).reorder m).external sep
    (confined_inv (confine u.fans.right u.fans.new_support) u.fans.valid.compatible.unit)

end Canopy

end
end FastLDMI.Gliding
