import FastLDMI.Window.Patch.Peel

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

structure Aperture (Y : Tier.Bin V K) (order : List V) (d : ℕ)
    (C : Finset V) (h : V) (f : V → K) (y : Store V K) (Z : Matrix V V K) : Prop where
  support : Foil.Row C h f
  rank : Crown.Ranked order C y.m h y.q f
  cells : Tier.Trial.EqualOn (· ∈ C) y.B (remainder y.m Z)
  below : ∀ i ∈ C, Deep Y order d (Crown.part C y.m i) (y.m i) (y.nodes (y.m i)) Z

theorem aperture (e : Deep Y order (d+1) E h (.fork l f y.toBed y.nodes) X)
    (w : ¬ Tier.Pinned Y (· ∈ E) h) :
    Aperture Y order d E h f y ((fan h f)ᵀ * X * fan h f) := by
  cases e with
  | closed p => exact (w (p _ _ _ _ rfl)).elim
  | fork a b v c => exact ⟨a,b,v,c⟩

theorem Aperture.same (a : Aperture Y order d E h f y X)
    (t : Tier.Trial.EqualOn (· ∈ E) X Z) : Aperture Y order d E h f y Z :=
  ⟨a.support,a.rank,fun i j v w => (a.cells _ _ v w).trans (Deep.equal_mask t _ _ _ v w),
    fun i v => (a.below i v).same (t.weaken fun _ r => Crown.inside r)⟩

theorem open_ok (z₀ : Tier.Move P Y x L D u θ)
    (a : Arbor.below (compose P.mate x D u) i = some (y,f))
    (v : Deep Y order (d+1) (cut x.m i) (x.m i) (x.nodes (x.m i)) X) :
    Aperture Y order d (cut (rename x D) i) (rename x D i) f y (raw P.mate x D u X) := by
  obtain ⟨p,s,w⟩ := opening z₀ a
  have n : D.mode i ≠ .full := by rw [p];decide
  obtain ⟨r,g⟩ := preserves z₀ n
  have y₀ : Aperture Y order d (cut x.m i) (x.m i) f y
      ((fan (x.m i) f)ᵀ * X * fan (x.m i) f) :=
    aperture (by rw [s] at v; exact v) (by rwa [as_clan])
  have y₁ := y₀.same ((bare z₀ n X).change
    (confine (mem_cut.mp y₀.support.member) (fun j t => mem_cut.mp (y₀.support.supported _ t)))
    |>.weaken (fun j t => mem_cut.mp t))
  have m : (· ∈ cut (rename x D) i) = (· ∈ cut x.m i) := by rw [as_clan,as_clan]; exact g
  have k : cut (rename x D) i = cut x.m i := by ext j; exact iff_of_eq (congrFun m _)
  have f₀ := induced a (r.symm ▸ y₀.support.unit) (D.transformed X)
  rw [g,r] at f₀
  change rename x D i = x.m i at r
  rw [k,r]
  exact y₁.same (f₀.weaken fun j t => mem_cut.mp t)

end Patch

end
end FastLDMI.Gliding
