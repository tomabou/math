import FastLDMI.Window.Cruise.Shear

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

structure Glide (P : Tier.Book V K) (Y : Tier.Bin V K) (t : Finset V)
    (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (a : V → Star.Kind) (f : V → K) : Prop where
  beginAt : Flight.Begin P Y t c θ x L
  bound : 1 ≤ θ
  flow : Flow x.m a t x.q c
  shear : Shear x.m a f
  fits : Matches x.m x.q f
  clear : Safe x.m a x.q ((cruise x.m a f).transformed x.B)

namespace Glide
variable (p : Glide P Y t c θ x L a f)
include p

theorem plan : Motion.Plan x.m x.B t x.q c (cruise x.m a f) := by
  have h := p.beginAt
  have r := h.cache.allowed (Span.all V)
  have w := p.flow
  have i := h.cache.active h.active
  exact ⟨i,r,w.shape f,fun _ _ _ => rfl,p.shear.graded w p.fits,
    p.shear.clear w p.fits r p.clear,complete_single (w.shape f) i.base.alt rfl⟩

theorem motion : Tier.Move P Y x L (cruise x.m a f) 1 θ :=
  ⟨p.beginAt.cache,p.beginAt.clear,p.bound,p.beginAt.cache.unit_stride p.plan,
    ⟨t,c,p.plan⟩,fun _ h _ r => h _ r.symm⟩

theorem next : Flight.Begin P Y t (c-1) (θ-1) (move P.mate x (cruise x.m a f) 1)
    (Tier.moved P.mate x L (cruise x.m a f) 1) := by
  obtain ⟨v,y⟩ := Patch.advance_ok p.motion
  refine ⟨v,y,⟨p.beginAt.active.single,?_⟩⟩
  intro i h
  change (advance P.mate x (cruise x.m a f) 1).q _ % 2 = _
  rw [Arbor.moving_price (P:=P.toInput) p.plan i h]
  have := p.beginAt.active.parity i h
  omega

end Glide

theorem rename_eq (x : Store V K) (a : V → Star.Kind) (f : V → K) :
    Arbor.rename x (cruise x.m a f) = x.m := by
  ext i; simp [Arbor.rename,cruise]

theorem not_many (x : Store V K) (a : V → Star.Kind) (f : V → K) (i : V)
    (w : ∀ i, x.m (x.m i) = x.m i) :
    ¬ Many x (cruise x.m a f) i := by
  rintro ⟨j,u,v⟩
  apply v
  change x.m j = i at u
  rw [← u, w]

end Cruise

end
end FastLDMI.Gliding
