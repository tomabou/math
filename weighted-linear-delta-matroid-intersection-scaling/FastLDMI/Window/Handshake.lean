import FastLDMI.Window.Certified

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} {a b : Option (H V)}

/-!
# Physical interface for one crossing

All charges and witness supports are supplied by scalar searches.
The second scan can now use the abstract prefix and representative
theorems for any grant list returned by those searches.
-/

structure Frontier (x : Store V K) (t : Finset V) (z : Trace (H V)) : Prop where
  arrival : Arrival x t
  covers : Covers x z
  ordered : z.Ordered (display x t)
  opens : z.Opens (display x t) (display (release x) t) (drift x)

theorem Departure.frontier [DecidableEq K] (w : Departure x t s P Y L d u c θ)
    (b₀ : ∀ i, r i < m) (i₀ : Function.Injective r)
    (q : Election s (display (stage P.mate x d u) t) (schedule s r m) (dilate m) r v) :
    Frontier (stage P.mate x d u) t (tie s r m v) :=
  ⟨arrival w.motion w.valid,(w.lowering b₀ v).covers w.motion,w.ordered b₀ i₀ q,
    opens w.motion w.valid (w.lowering b₀ v) (w.ordered b₀ i₀ q)⟩

def invite (x : Store V K) (t : Finset V) (z : Trace (H V))
    (T : H V → Finset (H V)) := z.roster (display x t) (drift x) T

theorem Frontier.ready {T : H V → Finset (H V)} (w : Frontier x t z)
    (q : ∀ i, z.on i → Award x t z i (T i)) :
    (invite x t z T).Ready (display (release x) t) :=
  w.ordered.ready w.opens (w.arrival.offered w.ordered w.covers w.opens q)

end
end FastLDMI.Gliding
