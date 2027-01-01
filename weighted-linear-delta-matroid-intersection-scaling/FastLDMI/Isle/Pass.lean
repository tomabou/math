import FastLDMI.Isle.Piece

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

variable {g r : V → K} {u : ℤ}

/-- Result of any number of units on the same component. -/
structure Pass (P : Input V K) (C : Finset V) (x : Store V K) (L : Matrix V V K)
    (p : ℤ) (f : V → K) (u : ℤ) (y : Store V K) (M : Matrix V V K) (g : V → K) : Prop where
  scene : Scene P C y M
  beam : Beam C y.q (p+u) g
  travel : Travel C x.q y.q L M f g u

namespace Pass
theorem start (z : Scene P C x L) (b : Beam C x.q p f) :
    Pass P C x L p f 0 x L f := by
  refine ⟨z,by rw [add_zero]; exact b,⟨?_,?_⟩⟩
  · intro W _ _ e v
    exact Rise.Bounds.refl (z.trim.unit v) _ le_rfl le_rfl
  intro W _ _ e v
  rw [Rise.Source,Rise.bridge,mul_nonsing_inv _ (z.trim.unit v),vecMul_one]

theorem compose {w : Store V K} (a : Pass P C x L p f l y M g)
    (b : Pass P C y M (p+l) g u w N r) : Pass P C x L p f (l+u) w N r :=
  ⟨b.scene,by rw [← add_assoc]; exact b.beam,
    a.travel.compose b.travel a.scene.border a.scene.forest.whole.2.1⟩

open Rise
theorem climbing {D : Store V K} {v : ℤ}
    (a : Climbing e (inside C) P Q D x N L h r v) (s : Span (inside C) e)
    (m : f ∘ e = Source e r N L) (n : 0 ≤ u)
    (b : Pass Q C x L (D.q h + v) f u y M g) :
    Climbing e (inside C) P Q D y N M h r (v+u) ∧ g ∘ e = Source e r N M := by
  have d := b.travel.read s
  rw [Source,m,Source,vecMul_vecMul,bridge_comp (a.new.unit s)] at d
  refine ⟨⟨b.scene.trim,add_nonneg a.time n,?_,?_⟩,d⟩
  · rw [← add_assoc (increase P Q e)]
    exact a.speed.compose (b.travel.speed s) (a.new.unit s)
  intro i g
  rw [Source,← d] at g
  rw [← add_assoc]
  exact b.beam.source _ g
end Pass

def releaseRow (m : V → V) (x : Store V K) (d : Decision V K) (f : V → K) :=
  (f ᵥ* d.back) ᵥ* (undo (stage m x d 1)).back

theorem unit (z : Scene P C x L) (b : Beam C x.q p f)
    (a : Hunt.Action x.m x.B x.q p f C d) :
    Pass P C x L p f 1 (advance (pad C P.mate) x d 1)
      (basisAfter (pad C P.mate) x d 1 L) (releaseRow (pad C P.mate) x d f) := by
  have k := (z.change a).pending
  let w := undo (stage (pad C P.mate) x d 1)
  have e : w.Coherent := k.undo_ok
  have m : Respects (d.next x.m x.q 1) (d.next x.m x.q 1) w.back := k.allowed
  have j : Borderless (inside C) w.back :=
    fun _ _ n => Stage.group z a _ _ (e.localBack n)
  have t := stationary e m (Stage.group z a) (Stage.local_stage z a) (Stage.basis z a)
    (f ᵥ* d.back)
  have u := (Stage.travel z a).compose t (Stage.local_stage z a) (Stage.basis z a)
  rw [add_zero] at u
  exact ⟨z.advance a,(Stage.move z a b).move j m,u⟩


end
end FastLDMI.Isle
