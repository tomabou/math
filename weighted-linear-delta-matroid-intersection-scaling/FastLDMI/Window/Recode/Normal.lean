import FastLDMI.Window.Recode.Forest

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

theorem equal_size :
    Tier.Inventory.size C = Tier.Inventory.size D := by
  classical
  unfold Tier.Inventory.size
  exact card_bij (fun i _ => g i)
    (fun i w => mem_filter.mpr ⟨mem_univ _,r.there _ (mem_filter.mp w).2⟩)
    (fun i w j k => (r.injective (mem_filter.mp w).2 (mem_filter.mp k).2).mp)
    (fun j w => ⟨e j,mem_filter.mpr ⟨mem_univ _,r.here _ (mem_filter.mp w).2⟩,
      r.right _ (mem_filter.mp w).2⟩)

theorem clip (s : Arbor.Real P C h q L t)
    (c : Tier.Clipped n .empty C h t) :
    Tier.Clipped n .empty D (g h) (twig e g t) := by
  induction s generalizing D with
  | point z => exact .point
  | pair z => exact .pair
  | @fork C h q L l f b M a z kids ih =>
    cases c with
    | held y _ _ => cases (show none = some h from y h z.center)
    | fork _ y k =>
      rw [twig]
      refine .fork (fun t => ?_) (fun u i w s => ?_) ?_
      · cases (show none = some (g h) from t (g h) (r.there _ z.center))
      · change b.q (e i) ≤ b.q (e (g h)) + _
        rw [r.left _ z.center]
        exact y (r.equal_size.trans_lt u) _ (r.here _ w) s
      intro i w
      have u : e ((bed e g b).m i) = b.m (e i) := r.left _ (z.low.internal (r.here _ w))
      rw [u]
      exact ih (e i) (r.here _ w) (r.child z.low w) (k (e i) (r.here _ w))

theorem normal (s : Forest P C x L) (t : Tier.Normal n .empty C x) :
    Tier.Normal n .empty D (view e g x) := by
  intro i w
  have y : e ((view e g x).m i) = x.m (e i) := r.left _ (s.internal (r.here _ w))
  change Tier.Clipped _ _ _ _ (twig e g (x.nodes (e ((view e g x).m i))))
  rw [y]
  exact (r.child s.toSurface w).clip (s.stored _ (r.here _ w)) (t _ (r.here _ w))

end Index

end Recode

end
end FastLDMI.Gliding
