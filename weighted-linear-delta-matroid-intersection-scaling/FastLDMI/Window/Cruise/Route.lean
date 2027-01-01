import FastLDMI.Window.Cruise.Timetable

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

def contact (x : Store V K) (f : V → K) (l : ℤ) :=
  (Carry.pending x.m (through x.m x.q f l)).transformed x.B

def event (x : Store V K) (a : V → Star.Kind) (f : V → K) (l : ℤ) :=
  Safe x.m a (prices x.m a x.q l) (contact x f (l+1))

structure Route (P : Tier.Book V K) (Y : Tier.Bin V K) (t : Finset V) (c θ : ℤ)
    (x : Store V K) (a : V → Star.Kind) (f : V → K) (l : ℤ) (y : Store V K)
    (M : Polar.Change V K) : Prop where
  flow : Flow x.m a t x.q c
  chosen : Schedule x.m a x.q f
  beginAt : Flight.Begin P Y t (c-l) (θ-l) y M
  names : y.m = x.m
  pricesEq : y.q = prices x.m a x.q l
  table : y.B = contact x f l

namespace Route

theorem start (e : Flight.Begin P Y t c θ x L) (r : Flow x.m a t x.q c)
    (z₀ : Schedule x.m a x.q f) : Route P Y t c θ x a f 0 x L := by
  refine ⟨r,z₀,by simpa using e,rfl,by ext; simp [prices],?_⟩
  rw [contact,z₀.zero,identity]

variable (p : Route P Y t c θ x a f l y M)
include p

theorem updated :
    (cruise y.m a (instant x.m x.q f l)).transformed y.B = contact x f (l+1) := by
  rw [p.table,p.names,(p.chosen.now l).mat,contact,contact,
    p.chosen.sum p.flow,add_transformed p.flow.fixed]

theorem step (u₁ : l < θ) (v₁ : event x a f l) :
    Glide P Y t (c-l) (θ-l) y M a (instant x.m x.q f l) := by
  refine ⟨p.beginAt,by omega,?_,?_,?_,?_⟩
  · rw [p.names,p.pricesEq]
    exact p.flow.after l
  · rw [p.names]
    exact p.chosen.now l
  · rw [p.names,p.pricesEq]
    exact p.chosen.aligned p.flow l
  rw [p.updated,p.names,p.pricesEq]
  exact v₁

end Route

end Cruise

end
end FastLDMI.Gliding
