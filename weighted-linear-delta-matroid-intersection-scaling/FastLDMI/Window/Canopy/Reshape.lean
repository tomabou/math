import FastLDMI.Window.Canopy.After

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
/-- A semantic history of all reoriented edges. Further geometric
invariants, such as common branch lengths, can be read directly from it. -/
inductive Reshape (P : Book V K) (Y : Tier.Bin V K) (R : V → Prop) :
    Store V K → Store V K → Matrix V V K → Prop where
  | same {x : Store V K} (fixed : ∀ i, x.m (x.m i) = x.m i) : Reshape P Y R x x 1
  | edge {x y z w} {C : Finset V} {h k l f g A}
      (start : Peel P Y (fun i => i ∈ C) h l f x z)
      (below : Reshape P Y R z w A)
      (stop : Splice (fun i => i ∈ C) k l g y w)
      (update : Fans (fun i => i ∈ C) z.q h f w.q k g l A)
      (active : ∀ i ∈ C, R i) :
      Reshape P Y R x y (Conform.turn A h f k g)

namespace Reshape
variable (v₀ : Reshape P Y R x y A)
include v₀

theorem mirror : Mirror P Y x y A := by
  induction v₀ with
  | same u => exact Mirror.refl _ _ u
  | edge a _ b w _ ih => exact a.install b ih w

theorem confined : Tier.Trial.Confined R A := by
  induction v₀ with
  | same => exact confined_one _
  | edge a _ b w t ih =>
    exact confined_mul (confined_mul ((confine w.right w.new_support).widen t) ih)
      ((confined_inv (confine w.left w.support) w.ready.compatible.unit).widen t)

theorem idle (r : ¬ R i) :
    y.m i = x.m i ∧ y.q i = x.q i ∧ y.nodes i = x.nodes i := by
  induction v₀ with
  | same => exact ⟨rfl,rfl,rfl⟩
  | edge a _ b w t ih =>
    have p := mt (t i) r
    rw [b.names _ p,a.names _ p,b.price _ p,a.price _ p,b.nodes _ p,a.nodes _ p]
    exact ih

theorem retained (p : Guarded Y (clan x.m i) (x.m i) (x.nodes (x.m i))) :
    Guarded Y (clan y.m i) (y.m i) (y.nodes (y.m i)) := by
  induction v₀ with
  | same => exact p
  | @edge x y z w C h k l f g A a _ b u t ih =>
    by_cases p₀ : i ∈ C
    · rw [a.area p₀,a.root p₀] at p
      obtain ⟨f',o,e,_⟩ := a.snap
      exact (a.ordinary (p _ _ _ _ e)).elim
    rw [a.classes p₀,a.root_out p₀,a.names _ p₀] at p
    rw [b.classes p₀,b.root_out p₀,b.names _ p₀]
    exact ih p

theorem finish (u : After n Y R y order X i d)
    (p : ¬R i ∨ Guarded Y (clan x.m i) (x.m i) (x.nodes (x.m i))) (b : ℕ) :
    After n Y R y order X i b := by
  refine ⟨u.clipped,fun r => .closed ?_⟩
  rw [as_clan]
  exact v₀.retained (p.resolve_left (not_not.mpr r))

end Reshape

end Canopy

end
end FastLDMI.Gliding
