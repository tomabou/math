import FastLDMI.TS2.Glue.Panel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Glue

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

variable {o : W ≃ U} {s : Slots U}

theorem Open.frame (d : Open P C x L X) (a : Surface P C x L)
    (t : Span C e) (z : ∀ i, e (heads i).val = i.val) :
    Frame X x e (d.family a t z).slots :=
  ⟨d.hub a t z,d.full a t z,funext (d.height a t z)⟩

theorem stamped (y : Stamp X Y e k u) (d : Open P C x L X) (a : Surface P C x L)
    (t : Span C e) (z : ∀ i, e (heads i).val = i.val)
    (v : ∀ i ∈ u.indices, (d.family a t z).slots.Allowed (u.pick i)) :
    Y.read e = (d.family a t z).combine k u := by
  have w : ∀ i, i ≠ k → i ∈ u.indices := fun i p => by simp [y.indices,p]
  have r : ∀ i, (Y.read e).pick i = ((d.family a t z).combine k u).pick i := by
    intro i
    ext j
    by_cases p : i = k
    · simp [p,Info.read,Shelf.combine,y.pick]
    simp [Info.read,Shelf.combine,y.pick,p,d.mask a t z (v _ (w _ p))]
  unfold Info.read Shelf.combine
  congr 1
  · rw [y.indices,insert_erase (mem_univ _)]
  · exact funext y.height
  · rw [d.rows a t z,y.grade]
  exact funext r

theorem final (y : Stamp X Y e k u) (d : Open P C x L X)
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
  rw [stamped (y.change u' j) d a.low m w x'.legal]
  apply branch a m c w (shelf := d.family a.low m w) p n (d.sound a.low m w)
  rw [d.rows a.low m w]
  exact x'

end Glue

end
end FastLDMI.TS2
