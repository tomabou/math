import FastLDMI.Global.Finder.Assort

/-! # Twinned layers under a replayed pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

variable {kids : V → Twig V K}
variable (a : Switch P Q D) (b : Branch P C h q L l f x O)
    (t : Clip.Renewal P C D h k l L N M y.q r g)
    (c : Stamp P Q C D x.q y.q O N (AllAt D C x kids y))
include a b t c

theorem inside_up (s : Span C e) (z : (P.reserve e q L).Attains (partOf e D)) :
    ∃ R, Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R
      (AllAt D C x kids y) := by
  obtain ⟨i,u⟩ := s.fill _ b.center
  obtain ⟨j,v⟩ := s.fill _ t.center
  obtain ⟨R,w⟩ := c.step s (b.descend s a.old z)
  have d (i : V) (m : C i) : Q.mate i ≠ i := by rw [a.mate]; exact b.ordinary _ m
  rw [Input.reserve_eq s b.ordinary,Input.reserve_eq s d] at w
  have m := w.before (b.row s u).compatible.preserves
  rw [b.lower s u] at m
  obtain ⟨z',d',o,n,p,e'⟩ := t.read s i j u v
  have hh := (b.attains s u z).clipped m (screen_projects _ _) rfl (b.face.unit s)
    (skew_sub a.old _) o n p
  dsimp only at hh
  rw [show (Q.tile e y.q N).q = y.q ∘ e from rfl,← e',b.rise s u,Q.update e y.q N (t.map s j v),t.rise Q s v] at hh
  rw [Input.reserve_eq s b.ordinary,Input.reserve_eq s d]
  exact ⟨_,hh.map fun k => k.1⟩


theorem twin (st : Stable P D) (st' : Stable Q D)
    (same : ∀ i j, C i → C j → (y.m i = y.m j ↔ x.m i = x.m j))
    (hold : (∀ i, C i → i ∉ D) → SameFan C h k f g x.q y.q O N)
    (w : Stamp P Q C D q r L M (Real Q C k r M (.fork l g y.toBed y.nodes))) :
    Stamp P Q C D q r L M (Retains D C h k (.fork l f x kids) (.fork l g y.toBed y.nodes)) := by
  refine ⟨w.parity,w.unit,?_⟩
  intro U _ _ e s z
  obtain ⟨R,u⟩ := w.step s z
  refine ⟨_,u.rel,u.approx,fun p => ?_⟩
  have old := b.face.reserve_safe s a.old
  obtain ⟨_,v⟩ := inside_up a b t c s z
  have x₀ := discharge s s old old v u p
  refine .fork (fun i j y v => (same _ _ y v).symm) (fun d =>
    inherited s b t a st st' (hold d) d ?_ u p) x₀
  intro i f
  exact (x₀ i f).head (fun i u => d _ u.1)

end Quiet

end
end FastLDMI.Global.Finder
