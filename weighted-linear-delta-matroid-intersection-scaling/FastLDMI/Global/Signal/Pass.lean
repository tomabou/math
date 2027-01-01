import FastLDMI.Global.Signal.Split

/-! # A descent independent of the index type of the actual marked response -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}


theorem pass (f : Stamp X Y e k u) (d : Ready P C x L X)
    (a : Branch P C h q M l φ x L)
    (t : Span C e) (z : e k = h) (fr : Frame X x e s)
    (v : u.Correct k s (X.contact x e) (X.probe x e k φ))
    (p : Alt P.mat) (n : Honest P)
    (b : Token P C h q M Y D (e c)) (m : c ≠ k) :
    ∃ J, Tracks u s (X.contact x e) (X.probe x e k φ) J c ∧ Traced P C x L X D e J := by
  obtain ⟨W,_,_,g,r,j,r',gr,gj,b⟩ := b
  obtain ⟨o,bv⟩ := r'.equiv t
  obtain ⟨heads,y⟩ := a.low.heads r'
  have i : o r = k := t.inj ((bv r).trans (gr.trans z.symm))
  have j' : o j = c := t.inj ((bv j).trans gj)
  have e' := funext bv
  change e ∘ o = g at e'
  have k' := d.frame a.low r' y
  have b' := fr.pullback t bv k'
  have x' := Relabel.correct (k := r) b' (pull_same o u) (by rw [i]; exact v)
  rw [← pull_contact,← i,← pull_probe,e'] at x'
  obtain ⟨E,v,w⟩ := divide (f.change bv i) d a r' gr k' x' p n y b
    (fun q => m (by rw [← j',q,i]))
  rw [show X.contact x g = (X.contact x e).submatrix o o by rw [←e',pull_contact],
    show X.probe x g r φ = X.probe x e k φ ∘ o by rw [←e',pull_probe,i]] at v
  have n := v.out b'
  rw [j'] at n
  exact ⟨_,n,w.out bv⟩

end
end FastLDMI.Global.Signal
