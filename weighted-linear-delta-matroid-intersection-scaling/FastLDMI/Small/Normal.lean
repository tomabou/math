import FastLDMI.Small.Open

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

variable {a₀ : Leap.Report V K}

theorem Knots.soar (k : Knots r x) (z : Scene P C x L) (t : Beam C x.q p f)
    (v : Leap.High C x p f h) (s : 0 < u) :
    Knots r (Leap.soar C x h f u) := by
  apply Loose.prune _ (Leap.High.scene z t v s).forest
  intro i a
  change x.m i = i at a
  change Under r (fun j => x.m j = i) (Leap.lengthen x (Leap.sweep x h f) h u i)
  rw [Leap.lengthen]
  split
  · exact Under.long (under (k _ a)) _ _ _
  exact under (k _ a)

theorem knots (g : Leap.Trace P C h x L p f u a₀ M) (z : Knots r x) :
    Knots r a₀.store := by
  induction g with
  | nil => exact z
  | endRun b t v s => exact z.soar b t v s
  | tick b t d _ _ ih =>
    apply ih; rw [d.eqn]; exact z.clean b d.found

theorem normal (g : Leap.Trace P C h x L p f u a₀ M) (z : Scene P C x L)
    (t : Tier.Normal r .empty (inside C) x) :
    Tier.Normal r .empty (inside C) a₀.store :=
  (knots g (toKnots z t)).normal g.pass.scene


end
end FastLDMI.Small
