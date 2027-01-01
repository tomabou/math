import FastLDMI.Shoal.Wall

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}


/-- A complete semantic terminal panel. All transit positions have
actual ordinary pairs. No position is needed for a heavy transit. -/
structure Panel (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H : Finset V) (l r : List V) (M : List (Band I V K)) (t : Finset V)
    (m : V → V) (F : Book V K n) (j₀ : Fin n → V)
    (v : I → V → K) (d₀ : I → Finset V) : Prop where
  plan : Plan h q B A p H l r (sites M) t
  ready : Ready q B v d₀ M
  aligned : Aligned M
  book : TJ.Many.Rule q B t ∅ m l B F j₀

def Passes (B : Matrix V V K) (A : Site V K) (p : V)
    (M : List (Band I V K)) (F : Book V K n) (v : I → V → K)
    (g : V → K) (e : Stop V n) (a : Finset I) :=
  ∃ D, Virtual B v M a D ∧ value A.normal g D (unitVec K p) (col F e) ≠ 0

def read (p : V) (F : Book V K n) (j₀ : Fin n → V) (d₀ : I → Finset V)
    (e : Stop V n) (a : Finset I) :=
  gather d₀ a ∪ part p F j₀ e

namespace Panel
variable (u₀ : Panel h q B A p H l r M t m F j₀ v d₀)
include u₀

theorem realize (u : ok l e) (k : Passes B A p M F v g e a) :
    ∃ e', ok l e' ∧ rank l e' ≤ rank l e ∧ ∃ a' E, Virtual B v M a' E ∧
      Beats a' a ∧ Won h B A g (read p F j₀ d₀ e' a') := by
  obtain ⟨D,w,o⟩ := k
  obtain ⟨x,y⟩ := value_right A.normal g D (unitVec K p)
  rw [y] at o
  obtain ⟨e',r,s,j⟩ := Stop.down u₀.plan u₀.book u o
  rw [←y] at j
  obtain ⟨a',E,n,b,l,_,z⟩ := w.rise u₀.ready u₀.aligned j
  have t := u₀.plan
  obtain ⟨v,k⟩ := Trial.ok t (Stop.trial t u₀.book r)
  exact ⟨_,r,s,_,_,z,l,(travel t.route.lane n t.calm v k).1,
    (readout t.route.lane n t.calm v k).mpr b⟩

end Panel


end
end FastLDMI.Shoal
