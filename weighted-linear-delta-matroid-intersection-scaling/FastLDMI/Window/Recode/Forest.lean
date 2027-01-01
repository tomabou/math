import FastLDMI.Window.Recode.Layer

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

namespace Index
variable (r : Index C D P Q e g)
include r

theorem branch (z : Arbor.Branch P C h q L l f b M)
    (y : Surface Q D (bed e g b) (M.submatrix e e)) :
    Arbor.Branch Q D (g h) (q ∘ e) (L.submatrix e e) l (f ∘ e)
      (bed e g b) (M.submatrix e e) := by
  refine ⟨y,z.positive,r.there _ z.center,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · obtain ⟨i,w,k⟩ := z.split
    refine ⟨g i,r.there _ w,?_⟩
    change g (b.m (e (g i))) ≠ g (b.m (e (g h)))
    rw [r.left _ w,r.left _ z.center]
    exact mt (r.injective (z.low.internal w) (z.low.internal z.center)).mp k
  · intro i w k
    apply z.ordinary _ (r.here _ w)
    rw [r.mate _ w] at k
    rw [←r.left _ (r.whole _ (r.here _ w)),k]
  · intro i w
    change b.q (e (g h)) % 2 = _
    rw [r.left _ z.center]; exact z.parity _ (r.here _ w)
  · rw [Function.comp_apply,r.left _ z.center,z.ready.1]
  · intro i w k
    change b.q (e (g h)) ≤ _
    rw [r.left _ z.center];exact z.ready.2 _ (r.here _ w) k
  · intro i w
    change q (e i) = if i = g h then b.q (e i) + l else b.q (e i) - l
    simp only [z.prices _ (r.here _ w),←r.injective (r.here _ w) z.center,r.right _ w]
  · intro A _ _ p s k d
    rw [Matrix.submatrix_submatrix,Matrix.submatrix_submatrix]
    exact z.map (r.span s) k (by rw [Function.comp_apply,d,r.left _ z.center])
  · intro A _ _ p s
    change (Q.tile p (b.q ∘ e) _).Ordinary
    rw [r.tile s];exact z.base (r.span s)
  intro A _ _ p s k d
  rw [r.tile s]
  exact z.top (r.span s) k (by rw [Function.comp_apply,d,r.left _ z.center])

theorem real (s : Arbor.Real P C h q L t) (sk : Alt Q.mat) :
    Arbor.Real Q D (g h) (q ∘ e) (L.submatrix e e) (twig e g t) := by
  induction s generalizing D with
  | point z => exact .point (r.point z)
  | pair z => exact .pair (r.pair z)
  | @fork C h q L l f b M a z kids ih =>
    have p (i) (w : D i) := ih (e i) (r.here _ w) (r.child z.low w)
    have s := r.surface (a:=a) z.low sk (by
      intro i w
      have y : e ((bed e g b).m i) = b.m (e i) := r.left _ (z.low.internal (r.here _ w))
      rw [y]
      exact p i w)
    rw [twig]
    refine .fork (r.branch z s) ?_
    intro i w
    have y : e ((bed e g b).m i) = b.m (e i) := r.left _ (z.low.internal (r.here _ w))
    rw [y];exact p i w

theorem forest (s : Forest P C x L) (sk : Alt Q.mat) :
    Forest Q D (view e g x) (L.submatrix e e) := by
  have p : ∀ i, D i →
      Arbor.Real Q (region D (view e g x).m ((view e g x).m i))
        ((view e g x).m i) (x.q ∘ e) (L.submatrix e e)
        ((view e g x).nodes ((view e g x).m i)) := by
    intro i w
    have y : e ((view e g x).m i) = x.m (e i) := r.left _ (s.internal (r.here _ w))
    change Arbor.Real _ _ _ _ _ (twig e g (x.nodes (e ((view e g x).m i))))
    rw [y]
    exact (r.child s.toSurface w).real (s.stored _ (r.here _ w)) sk
  exact ⟨r.surface (a:=x.nodes) s.toSurface sk p,p⟩

end Index

end Recode

end
end FastLDMI.Gliding
