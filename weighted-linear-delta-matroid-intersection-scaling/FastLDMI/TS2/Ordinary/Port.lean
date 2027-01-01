import FastLDMI.TS2.Ordinary.Rename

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

variable (d : Open P C x L X) (a : Branch P C h q M l φ x L)
    (t : Span C e) (m : e k = h) (z : ∀ i, e (heads i).val = i.val)
    (p : Alt P.mat) (n : Honest P)
include d a t z

theorem sound : Direct.Open (d.family a.low t z) (Outputs P x L e) :=
  fun i => ⟨d.sound a.low t z i,rfl⟩

include m p n

theorem usable :
    (d.family a.low t z).slots.Total (X.contact x e) (X.probe x e k φ) := by
  have y := embedded p n a.face t m
  rw [←formation a t m] at y
  have v := Direct.total (meeting a t m z p) y (sound d a t z) (no_inside a t)
  rw [d.rows a.low t z] at v
  exact v

theorem merged (v : Direct.Solution u k (d.family a.low t z).slots
    (X.contact x e) (X.probe x e k φ)) :
    Valid k (P.tile e q M) ((d.family a.low t z).combine k u) := by
  have y := embedded p n a.face t m
  rw [←formation a t m] at y ⊢
  apply Direct.propagate (meeting a t m z p) y (sound d a t z) (no_inside a t)
  rw [d.rows a.low t z]
  exact v

end Ordinary

end
end FastLDMI.TS2
