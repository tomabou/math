import FastLDMI.Bundle.Transport
import FastLDMI.Ports.Power

/-!
# Semantics of a physical price table

An input choice J is mapped to a plane. Every projection of that
plane must have exposure cost at most the fee of J. The signed score
uses twice the cost minus a quantity common to all J.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar

structure Table (V K : Type) where
  legal : Finset V → Prop
  fee : Finset V → ℤ
  q : V → ℤ
  map : Change V K

namespace Table
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {S T : Table V K} {P R : Rep V K} {A : Change V K} {J D : Finset V}
  {q : V → ℤ} {h : V} {l : ℤ}

def cap (T : Table V K) (J : Finset V) := 2 * T.fee J - ∑ j, T.q j
def state (T : Table V K) (J : Finset V) := T.map * graph J 0
def Exact (T : Table V K) (J : Finset V) (P : Rep V K) :=
  Layer (T.state J) T.q (T.cap J) P
def offers (T : Table V K) (P : Rep V K) :=
  ∃ J, T.legal J ∧ T.Exact J P

/-- An alternating isometry may contain deferred coordinate swaps.
Such maps preserve neither the vertical plane nor the number of
exposed coordinates. Safety requires only the price filtration bound. -/
structure Safe (T : Table V K) : Prop where
  iso : Iso T.map
  bound : ∀ J, T.legal J → Under (T.state J) T.q (T.cap J)

structure Ordinary (T : Table V K) : Prop extends Safe T where
  even : ∀ {J}, T.legal J → Even (T.state J)

structure Good (T : Table V K) (h : V) : Prop extends Ordinary T where
  full : Full h T.offers

theorem Safe.plane (u : T.Safe) (J : Finset V) : Plane (T.state J) :=
  u.iso.map (coord_plane J)

/-- The common case without swaps follows from a preserved cardinality
filtration and even legal input cardinalities. -/
theorem Ordinary.of_count (count : Preserves (fun _ => 1) (fun _ => 1) T.map)
    (bound : ∀ J, T.legal J → Under (T.state J) T.q (T.cap J))
    (paired : ∀ J, T.legal J → J.card % 2 = 0) : T.Ordinary :=
  ⟨⟨count.toIso,bound⟩,fun {J} j => count.even (coord_plane J)
    ((graph_shows ..).even (coord_plane _) (paired J j))⟩

theorem Safe.estimate (s : T.Safe) (j : T.legal J) (e : Shows (T.state J) D) :
    cost T.q D ≤ T.fee J := by
  have b := s.bound _ j _ e
  rw [score_eq,cap] at b; omega

theorem Safe.equality (s : T.Safe) (j : T.legal J) (D : Finset V) :
    (∃ P, T.Exact J P ∧ Shows P D) ↔ Shows (T.state J) D ∧ cost T.q D = T.fee J := by
  constructor
  · rintro ⟨P,k,e⟩
    obtain ⟨g,b⟩ := (Layer.test k _).mp e
    rw [score_eq,cap] at b
    exact ⟨g,by omega⟩
  · rintro ⟨e,f⟩
    have q : score T.q D = T.cap J := by rw [score_eq,f,cap]
    have u : Peak (T.state J) T.q D := ⟨e,by rw [q]; exact s.bound J j⟩
    have g := u.layer (s.plane J)
    rw [q] at g
    exact ⟨_,g,(g.test _).mpr ⟨e,q⟩⟩

theorem Safe.tight_empty (s : T.Safe) (j : T.legal J) :
    (∃ P, T.Exact J P ∧ Shows P ∅) ↔ Shows (T.state J) ∅ ∧ T.fee J = 0 := by
  rw [s.equality j]; simp [cost,eq_comm]

theorem Exact.plane (h : T.Exact J P) : Plane P := Layer.plane h

theorem Exact.change (h : T.Exact J P) (e : Same P R) : T.Exact J R :=
  Layer.change h (Same.refl _) e

def act (T : Table V K) (A : Change V K) : Table V K :=
  {T with map := A * T.map}

theorem act_state (T : Table V K) (A : Change V K) (J : Finset V) :
    (T.act A).state J = A * T.state J := Matrix.mul_assoc ..

theorem Safe.act (u : T.Safe) (a : Preserves (fun _ => 1) (fun _ => 1) A)
    (w : Preserves T.q T.q A) : (T.act A).Safe := by
  refine ⟨a.toIso.mul u.iso,fun J j => ?_⟩
  rw [act_state]; exact (u.bound J j).map (u.plane _) w

theorem Ordinary.act (u : T.Ordinary) (a : Preserves (fun _ => 1) (fun _ => 1) A)
    (w : Preserves T.q T.q A) : (T.act A).Ordinary := by
  refine ⟨u.toSafe.act a w,fun {J} j => ?_⟩
  rw [act_state]
  exact a.even (u.plane _) (u.even j)

theorem Exact.act (e : T.Exact J P) (w : Preserves T.q T.q A) :
    (T.act A).Exact J (lead (price T.q) (price T.q) A * P) := by
  unfold Exact; rw [act_state]; exact Layer.map e w

theorem Safe.unact (u : T.Safe) (e : (T.act A).Exact J P) (w : Preserves T.q T.q A) :
    ∃ R, T.Exact J R ∧ Same (lead (price T.q) (price T.q) A * R) P := by
  unfold Exact at e
  rw [act_state] at e
  have k := e.map w.inv
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ w.unit,Matrix.one_mul] at k
  have g := k.map w
  exact ⟨_,k,g.unique e⟩

end Table
end FastLDMI.Polar
