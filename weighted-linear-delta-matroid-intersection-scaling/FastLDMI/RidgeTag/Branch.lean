import FastLDMI.RidgeTag.Children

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


variable (a : Switch P Q D) (b : Branch P C h q L l f x O)
    (t : Clip.Renewal P C D h k l L N M y.q r g)
    (c : Stamp P Q C D x.q y.q O N (Children Q C D y N))
include a b t c

theorem inside_up (s : Span C e) (z : (P.reserve e q L).Attains (partOf e D)) :
    ∃ R, Table.Up (P.reserve e q L) (Q.reserve e r M) (partOf e D) R
      (Children Q C D y N) := by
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

theorem branch (pr : Prior P D)
    (w : Stamp P Q C D q r L M (Real Q C k r M (.fork l g y.toBed y.nodes))) :
    Stamp P Q C D q r L M (Small.Marked Q D C k r M (.fork l g y.toBed y.nodes)) := by
  refine ⟨w.parity,w.unit,?_⟩
  intro U _ _ e s z
  obtain ⟨R,u⟩ := w.step s z
  refine ⟨_,u.rel,u.approx,fun p => ?_⟩
  have old := b.face.reserve_safe s a.old
  obtain ⟨_,v⟩ := inside_up a b t c s z
  have kids := discharge s s old old v u p
  have j := u.finish p
  cases j with
  | fork b₀ f₀ =>
    refine .fork b₀ (fun m {_} _ _ {_} d => lift_active pr a b b₀.face m w s z u p d) ?_
    obtain ⟨j,e₀⟩ := s.fill _ t.center
    have m := congrArg (fun Z => (fan j (g ∘ e))⁻¹ * Z)
      ((b₀.map s j e₀).symm.trans (t.map s j e₀))
    dsimp only at m
    rw [← Matrix.mul_assoc,nonsing_inv_mul _ (fan_unit (t.row b s e₀).unit),Matrix.one_mul,
       ← Matrix.mul_assoc,nonsing_inv_mul _ (fan_unit (t.row b s e₀).unit),Matrix.one_mul] at m
    intro i h
    refine move (kids _ h) ⟨fun _ _ => rfl,?_⟩
    intro i j v w
    obtain ⟨i,rfl⟩ := s.fill _ v.1
    obtain ⟨j,rfl⟩ := s.fill _ w.1
    exact congrFun (congrFun m i) j


end
end FastLDMI.RidgeTag
