import FastLDMI.Window.Canopy.Deep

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
structure Before (n : ℕ) (Y : Tier.Bin V K) (R : V → Prop) (x : Store V K)
    (i : V) (d : ℕ) : Prop where
  loose : Slack n Y d (clan x.m i) (x.m i) (x.nodes (x.m i))
  still : ¬ R i → Clipped n Y (clan x.m i) (x.m i) (x.nodes (x.m i))

namespace Before
variable (a : Before n Y R x i d)
include a

theorem later : Before n Y R x i (d+1) := ⟨a.loose.raise,a.still⟩

theorem limit (p : ¬ R i ∨ Guarded Y (clan x.m i) (x.m i) (x.nodes (x.m i))) (b : ℕ) :
    Before n Y R x i b :=
  ⟨.done (p.elim a.still a.loose.guarded),a.still⟩

theorem sibling (u : Peel P Y (· ∈ C) h l f x z) (p : i ∉ C) :
    Before n Y R z i d := by
  rcases a with ⟨v,w⟩
  rw [u.classes p,u.root_out p,u.names _ p] at v w
  exact ⟨v,w⟩

end Before

theorem incoming (v : Tier.Normal n Y All x) (R : V → Prop) (i : V) (d : ℕ) :
    Before n Y R x i d := by
  have p := v i trivial
  rw [closed_clan (closed_all x.m) (show All i from trivial)] at p
  exact ⟨.done p,fun _ => p⟩

theorem open_next (u : Peel P Y (· ∈ C) h l f x z)
    (a : Before n Y R x h (d+1)) (p : i ∈ C) (r : R i) :
    Before n Y R z i d := by
  obtain ⟨g,o,e,w,_⟩ := u.snap
  have s := a.loose
  rw [u.area u.left,u.root u.left,e] at s
  have y := s.cut u.ordinary i p
  have m : o.m i ∈ C := by
    rw [←w.names _ p]
    exact (u.closed (u.fixed _)).mpr p
  refine ⟨?_,fun t => (t r).elim⟩
  rw [← closed_clan u.closed p,w.area p,w.names _ p,w.node _ m]
  exact y

/-- Conditions at one root after the two passes. The raw contact
table only has to expose the requested depth. -/
structure After (n : ℕ) (Y : Tier.Bin V K) (R : V → Prop) (x : Store V K)
    (order : List V) (X : Matrix V V K) (i : V) (d : ℕ) : Prop where
  clipped : Tier.Clipped n Y (clan x.m i) (x.m i) (x.nodes (x.m i))
  depth : R i → Deep Y order d (cut x.m i) (x.m i) (x.nodes (x.m i)) X

theorem initial (v : Before n Y R x i 0) (order : List V) (X : Matrix V V K) :
    After n Y R x order X i 0 :=
  ⟨v.loose.zero,fun _ => .zero⟩

theorem normal (v : ∀ i, After n Y R x order X i d) : Tier.Normal n Y All x := by
  intro i h
  rw [closed_clan (closed_all x.m) (show All i from trivial)]
  exact (v i).clipped

end Canopy

end
end FastLDMI.Gliding
