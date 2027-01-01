import FastLDMI.TS2.Ordinary.Leaf

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Ordinary

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

open Genuine
variable {s : Slots U}

theorem solve (y : Stamp X Y e k u) (d : Open P C x L X)
    (a : Branch P C h q M l φ x L)
    (t : Span C e) (z : e k = h) (f : Frame X x e s)
    (v : Direct.Solution u k s (X.contact x e) (X.probe x e k φ))
    (p : Alt P.mat) (n : Honest P) (off : Contained C Y) :
    Done P C h q M Y := by
  refine ⟨off,?_⟩
  intro W _ _ g m r c
  obtain ⟨o,u'⟩ := m.equiv t
  have j : o r = k := t.inj ((u' r).trans (c.trans z.symm))
  obtain ⟨b,w⟩ := a.low.heads m
  have e' : e ∘ o = g := funext u'
  have x' := correct (k := r) (f.pullback t u' (d.frame a.low m w))
      (pull_same o u) (by rw [j]; exact v)
  rw [← pull_contact,← j,← pull_probe,e'] at x'
  rw [stamped (y.change u' j) d a.low m w x'.legal]
  exact merged d a m c w p n x'

end Ordinary

end
end FastLDMI.TS2
