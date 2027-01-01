import FastLDMI.RidgeTag.Active
import FastLDMI.Replay.State

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.RidgeTag
open Polar Bundle Arbor Unroll
noncomputable section
variable {V K U W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V} {d : W → V}
  {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ : Twig V K} {i j : V}
  {X : Prop}


theorem lift_active (a : Prior P D) (sw : Switch P Q D) (b : Branch P C h q L l f x O)
    (v : Face Q C k r M) (m : ∃ i ∈ D, C i)
    (c : Stamp P Q C D q r L M X) (s : Span C e)
    (t : (P.reserve e q L).Attains (partOf e D))
    {R : Polar.Change U K} (w : Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R X)
    (p : Preserves (r ∘ e) (q ∘ e) R) (u : Span C d) :
    Tier.Track.Active (Q.tile d r M) (Tier.Sectional.pull d D) := by
  have old := b.face.reserve_safe u sw.old
  have y := across u s old t
  obtain ⟨S,j⟩ := c.step u y
  have k : Preserves (r ∘ d) (q ∘ d) S := by
    have g : Table.Up (P.reserve d q L) (Q.reserve d r M) (partOf d D) S
        (Preserves (r ∘ d) (q ∘ d) S) := ⟨j.rel,j.approx,fun x => x⟩
    exact discharge u s old (b.face.reserve_safe s sw.old) g w p
  have o : ∀ i, C i → Q.mate i ≠ i := by rw [sw.mate]; exact b.ordinary
  rw [Input.reserve_eq u b.ordinary,Input.reserve_eq u o] at j
  rw [Input.reserve_eq u b.ordinary] at y
  exact (prior_active a sw.old b.face b.ordinary m u y).reversed j.rel k
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (empty_exact b.face u) (empty_exact v u)

omit [Fintype V] in
theorem move (z : Small.Marked P D C h q L τ) (v : Agrees C q r L M) :
    Small.Marked P D C h r M τ := by
  cases z with
  | point => exact .point
  | pair => exact .pair
  | fork b hit kids =>
    refine .fork (b.congr v) ?_ kids
    intro h U _ _ e s
    rw [v.tile s]
    exact hit h s


end
end FastLDMI.RidgeTag
