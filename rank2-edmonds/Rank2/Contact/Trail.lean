import Rank2.Contact.Plan
/-! Remember how each dead site was reached. Only the prefix, axis
and target are needed, with no field elements in the control label. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 


structure Cause (m : ℕ) where
  before : Area m
  axis : Fin 2
  side : Fin 2

structure Cause.Valid (B : Mid m K) (H : Flat m K) (k : ℕ) (i j : Fin m)
    (c : Cause m) : Prop where
  pocket : Pocket H.toRoute i c.before
  size : c.before.card ≤ k^2
  hit : ¬ Stops B c.before (H.axis (i,c.axis)) (Pi.single (j,c.side) 1)

structure Trail (m : ℕ) where
  area : Area m
  why : Fin m → Cause m

structure Trace (B : Mid m K) (H : Flat m K) (k : ℕ) (i : Fin m) (t : Trail m) : Prop where
  pocket : Pocket H.toRoute i t.area
  cause : ∀ j ∈ t.area, j ∈ H.toRoute.dead → (t.why j).Valid B H k i j

def Trail.seed (C : Route m) (i : Fin m) : Trail m := ⟨C.zone i,fun _ => ⟨∅,0,0⟩⟩

def Trail.add (t : Trail m) (α : Fin 2) (e : T) : Trail m :=
  ⟨insert e.1 t.area,Function.update t.why e.1 ⟨t.area,α,e.2⟩⟩

def Trail.spent (k : ℕ) (t : Trail m) := min (k^2) t.area.card

variable {t t' : Trail m}

theorem initial (B : Mid m K) (H : Flat m K) (k : ℕ) (i : Fin m) :
    Trace B H k i (Trail.seed H.toRoute i) :=
  ⟨pocket ..,fun _ hi he => (Route.dead_outside hi he).elim⟩

theorem Trace.advance (ht : Trace B H k i t) (hs : t.area.card < k^2)
    (h : Lens.Success B (H.axis (i,α)) t.area (Lens.dormant H.toRoute K)
      (Lens.sites t.area) (some e)) :
    Trace B H k i (t.add α e) ∧ (t.add α e).spent k = t.spent k + 1 := by
  obtain ⟨he,hn,hh⟩ := Lens.off_some h
  refine ⟨⟨ht.pocket.add he,?_⟩,?_⟩
  · intro j hj hd
    change j ∈ insert e.1 t.area at hj
    by_cases hje : j = e.1
    · subst j
      simp only [Trail.add,Function.update_self]
      exact ⟨ht.pocket,hs.le,hh⟩
    rw [Trail.add]
    simp only [Function.update_of_ne hje]
    exact ht.cause j ((mem_insert.mp hj).resolve_left hje) hd
  simp only [Trail.spent,Trail.add,card_insert_of_notMem hn];omega

theorem Trace.common (ht : Trace B H k i t) (hu : Trace B H k j t')
    (hp : H.toRoute.Split) (hne : i ≠ j)
    (hi : i₀ ∈ t.area) (hj : i₀ ∈ t'.area) : i₀ ∈ H.toRoute.dead := by
  by_contra hh
  exact hne (hp ((ht.pocket.mem hh).mp hi) ((hu.pocket.mem hh).mp hj))

end Round
end Rank2.Local

