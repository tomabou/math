import FastLDMI.Global.Badge.Stamp

/-! # From a certificate in one prescribed numbering to any later view -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}
    {o : W ≃ U} {s : Slots U}


theorem Stamp.universal (y : Stamp X Y e k u) (d : Ready P C x L X)
    (a : Branch P C h q M l φ x L)
    (t : Span C e) (z : e k = h) (f : Frame X x e s)
    (v : u.Correct k s (X.contact x e) (X.probe x e k φ))
    (p : Alt P.mat) (n : Honest P) (m : Span C g) (c : g r = h) :
    ∃ w : Board r (Y.read g), w.exact (P.tile g q M) (· ⊆ univ) := by
  obtain ⟨o,u'⟩ := m.equiv t
  have j : o r = k := t.inj ((u' r).trans (c.trans z.symm))
  obtain ⟨b,w⟩ := a.low.heads m
  have e' : e ∘ o = g := funext u'
  have x' := Relabel.correct (k := r) (f.pullback t u' (d.frame a.low m w))
      (pull_same o u) (by rw [j]; exact v)
  rw [← pull_contact,← j,← pull_probe,e'] at x'
  rw [(y.change u' j).record d a.low m w x'.legal]
  apply branch a m c w (shelf := d.family a.low m w) p n (d.sound a.low m w)
  rw [d.rows a.low m w]
  exact x'

theorem filled (t : Span C e)
    (p : Contained C X) (d : Function.Injective (X.height ∘ e)) (n : X.price h = q h)
    (f : X.transform.submatrix e e = X.physical.submatrix e e * (L.submatrix e e)ᵀ)
    (r : Shadow.Rows (X.price ∘ e) (q ∘ e) (X.transform.submatrix e e) (X.grade.submatrix e e)) :
    Filled C h q L X := by
  refine ⟨p,?_,n,?_,?_⟩
  · intro i j u v a
    obtain ⟨i,rfl⟩ := t.fill _ u
    obtain ⟨j,rfl⟩ := t.fill _ v
    exact congrArg e (d a)
  · intro W _ _ g m
    obtain ⟨o,z⟩ := m.equiv t
    rw [← show e ∘ o = g from funext z,← submatrix_submatrix,f,← submatrix_mul_equiv _ _ _ o]
    rfl
  intro W _ _ g m
  obtain ⟨o,z⟩ := m.equiv t
  rw [← show e ∘ o = g from funext z]
  exact ⟨fun _ _ u => r.order u,Matrix.ext fun i j =>
    congrFun (congrFun r.leading (o i)) (o j)⟩

end
end FastLDMI.Global.Badge
