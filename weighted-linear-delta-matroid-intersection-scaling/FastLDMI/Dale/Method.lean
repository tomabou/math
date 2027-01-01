import FastLDMI.Dale.Source
import FastLDMI.Arms.TJ.Multiple

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}

variable {x : Input C f q p r Q k}
    {y₀ : Step C.hub C.form s f A t}
    {z : Trek C.hub C.form s f (A::P) b}


def width (C : Context U V K) (p : V) (r : List V) (A : Site V K) :=
  if (flag C.star p A).val then r.length+1 else A.zone.card+1

def work (d : Axis V) (C : Context U V K) (p : V) (A : Site V K) :=
  if (flag C.star p A).val then d.len+1 else A.zone.card+1

theorem width_pos : 1 ≤ width C p r A := by unfold width;split <;> omega

theorem work_pos : 1 ≤ work d C p A := by unfold work;split <;> omega

def rate (k : ℕ) := Lagoon.rate k (Many.Extended.cost k) +
  Brook.rate (TJ.Extended.cost k) + 100

theorem rate_le : 100 ≤ rate k := by unfold rate;omega

variable [DecidableEq K]

def method (w₀ : Axis U) (d : Axis V) (C : Context U V K)
    (q : V → V) (p : V) (r : List V) (k : ℕ) : Method U V K :=
  fun A b => Pulse.test b
    (fun _ => Lagoon.compute w₀ d C.project C.blank C.pivot k (Many.Extended.machine d k)
      (Many.Extended.serves d k).det C.hub q C.form A p C.star C.dummy C.mate C.arms r)
    (fun _ => Brook.compute U d (TJ.Extended.machine d k)
      (TJ.Extended.serves d k).det q C.form A C.dummy C.mate)

theorem extra {G F : Unit → Pulse (Folio U V K)} {z : Bool} {b n c c' : ℕ}
    (h : Provided C A (if z then G () else F ()) c (d.len+1) b n)
    (y : c+2 ≤ c') (u : 1 ≤ b) :
    Provided C A (Pulse.test z G F) c' (d.len+1) b n := by
  suffices t : ∀ Y, Provided C A Y c (d.len+1) b n →
      ∃ L, Carries C A L Y.val c' (d.len+1) b n ∧
        2+Y.time ≤ c'*(b+L.rods.length)*(d.len+1) by
    unfold Provided
    rw [Pulse.test_val,Pulse.test_time]
    cases z <;> exact t _ h
  rintro Y ⟨L,l,w⟩
  refine ⟨_,l.mono (by omega) le_rfl le_rfl le_rfl,?_⟩
  have a := Nat.mul_le_mul_right (d.len+1) (Nat.mul_le_mul_right (b+L.rods.length) y)
  ring_nf at a w ⊢;omega


end
end FastLDMI.Dale
