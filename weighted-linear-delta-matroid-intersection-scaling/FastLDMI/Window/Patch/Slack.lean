import FastLDMI.Window.Patch.Pending

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

theorem Copy.clipped (z₀ : Copy C p p') (e : Tier.Clipped n Y C h p) :
    Tier.Clipped n Y C h p' := by
  cases z₀ with
  | same => exact e
  | pair => exact .pair
  | fork y _ =>
    cases e with
    | held b w t => exact .held b w t
    | fork b w t =>
      exact .fork b (fun s i p r => w s i p (by rwa [← y i p])) t

theorem Copy.slack (z₀ : Copy C p p') (e : Canopy.Slack n Y d C h p) :
    Canopy.Slack n Y d C h p' := by
  cases e with
  | done v => exact .done (z₀.clipped v)
  | next b t =>
    cases z₀ with
    | same | fork => exact .next b t

theorem modify (e : Canopy.Slack n Y d C h (.fork l f b₀ a))
    (u : ℤ) (g : V → K) : Canopy.Slack n Y (d+1) C h (.fork u g b₀ a) := by
  cases e with
  | done r =>
    cases r with
    | held p t v => exact .done (.held p t v)
    | fork p _ v => exact .next p fun i y => .done (v i y)
  | next p y => exact .next p fun i t => (y i t).raise

theorem retouch (z₀ : Canopy.Slack n Y d C h (x.nodes h)) (b : ¬ Many x D h)
    (u : ℤ) (m : V → V) : Canopy.Slack n Y (d+1) C h (node m x D u h) := by
  classical
  cases e : D.mode h with
  | off => simpa only [node,e] using z₀.raise
  | pin =>
    simp only [node,e]
    generalize x.nodes h = t at z₀ ⊢
    cases t with
    | point | pair => exact z₀.raise
    | fork => exact modify z₀ _ _
  | full =>
    simp only [node,e,if_neg b,prolong]
    generalize x.nodes h = t at z₀ ⊢
    cases t with
    | point => exact .done .point
    | pair => exact .done .pair
    | fork => exact modify z₀ _ _

end Patch

end
end FastLDMI.Gliding
