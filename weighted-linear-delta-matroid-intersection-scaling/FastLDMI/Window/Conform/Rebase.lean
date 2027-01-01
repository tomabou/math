import FastLDMI.Window.Conform.Transport

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

namespace Lens

omit [Fintype V] in
theorem rebase (a : Lens C x y) (u : Tier.Branch P C h p M l f x.toBed L)
    (w : Cache P Y C x L) (r : ∀ i, C i → g i = f i) :
    Tier.Branch P C h p M l g y.toBed L := by
  refine ⟨⟨u.positive,u.center,u.ordinary,?_,⟨(r _ u.center).trans u.ready.1,?_⟩,
    ?_,?_,u.top⟩,(a.cache w).toSheet,?_,?_⟩
  · intro i z;rw [a.price _ u.center,a.price _ z,u.parity _ z]
  · intro i z e
    rw [a.price _ u.center,a.price _ z]
    exact u.ready.2 i z (by rwa [← r i z])
  · intro i z;rw [a.price _ z,u.prices _ z]
  · intro U _ _ E s
    have v : P.tile E y.q M = P.tile E x.q M := by
      unfold Book.tile
      rw [show y.q ∘ E = x.q ∘ E from funext fun i => a.price _ (s.mem i)]
    rw [v]; exact u.base s
  · obtain ⟨i,b,d⟩ := u.split
    exact ⟨i,b,by rw [a.names _ b,a.names _ u.center]; exact d⟩
  intro U _ _ E s i b
  rw [show g ∘ E = f ∘ E from funext fun j => r _ (s.mem j),
    show y.B.submatrix E E = x.B.submatrix E E from
      Matrix.ext fun j k => a.cells _ _ (s.mem j) (s.mem k),u.map s i b]

end Lens

structure Peel (P : Book V K) (Y : Tier.Bin V K) (C : V → Prop)
    (h : V) (l : ℤ) (f : V → K) (x z : Store V K) : Prop extends Seam C h l f x z where
  skin : Skin P Y x
  ordinary : ¬ Tier.Pinned Y C h
  support : ∀ i, f i ≠ 0 → C i
  snap : ∃ f', ∃ o : Store V K, x.nodes h = .fork l f' o.toBed o.nodes ∧
    Lens C o z ∧ ∀ i, C i → f i = f' i

structure Splice (C : V → Prop) (k : V) (l : ℤ) (g : V → K)
    (y w : Store V K) : Prop extends Seam C k l g y w where
  image : ∃ o : Store V K, y.nodes k = .fork l g o.toBed o.nodes ∧ Lens C w o

variable {z w : Store V K}

namespace Peel
variable (u : Peel P Y C h l f x z)
include u

theorem low (a : Stored P Y C h x.q M (x.nodes h)) :
    ∃ L, Tier.Branch P C h x.q M l f z.toBed L ∧ Cache P Y C z L := by
  obtain ⟨f',o,b,v,r⟩ := u.snap
  obtain ⟨L,m,n⟩ := a.regular b u.ordinary
  exact ⟨L,v.rebase m n r,v.cache n⟩

theorem valid : ∃ M L, Tier.Branch P C h x.q M l f z.toBed L ∧ Cache P Y C z L := by
  obtain ⟨M,a⟩ := u.skin.stored h
  rw [u.area u.left,u.root u.left] at a
  exact ⟨M,u.low a⟩

theorem ready : Ready z.q h f := by
  obtain ⟨_,_,t,-⟩ := u.valid
  exact ⟨t.ready.1, fun i m => t.ready.2 i (u.support i m) m⟩

theorem guard (a : Tier.Guard Y C h (x.nodes h) t) : Tier.Clear Y C z (t-l) := by
  obtain ⟨f',o,b,v,r⟩ := u.snap
  obtain ⟨M,n⟩ := u.skin.stored h
  rw [u.area u.left,u.root u.left] at n
  obtain ⟨L,-,w⟩ := n.regular b u.ordinary
  rw [b] at a
  exact v.clear w (a.below u.ordinary)

end Peel

end Conform

end
end FastLDMI.Gliding
