import FastLDMI.Rebuild.Parity
import FastLDMI.Forest.View

/-!
# Transporting a branch by a physical pivot

The comparison sends the actual state of every old selection to its
new state after toggling D. The offset in the sum of prices is exactly
twice the fee, so the signed score bound is unchanged.
-/
open Matrix Finset Sum
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Table
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {S T : Table V K} {J D : Finset V} {A : Change V K} {P R : Rep V K}
  {h k : V} {l : ℤ}

structure Relation (T S : Table V K) (D : Finset V) (A : Change V K) : Prop where
  inputs : ∀ J, T.legal (J ∆ D) ↔ S.legal J
  cap : ∀ J, S.legal J → T.cap (J ∆ D) = S.cap J
  coord : A * S.map = T.map * turn K D

theorem twice (J D : Finset V) : J ∆ D ∆ D = J := by ext; simp only [mem_symmDiff]; tauto

namespace Relation
variable (g : Relation T S D A)
include g

theorem legal (t : T.legal J) : S.legal (J ∆ D) :=
  (g.inputs _).mp (by rw [twice]; exact t)

theorem state (J : Finset V) :
    Same (A * S.state J) (T.state (J ∆ D)) := by
  rw [Table.state,Table.state,← Matrix.mul_assoc,g.coord,Matrix.mul_assoc]
  exact ((turn_coord K D J).map _).symm

theorem rise (k h : V) (l : ℤ) : Relation (T.rise k l) (S.rise h l) D A := by
  refine ⟨g.inputs,fun J j => ?_,g.coord⟩
  rw [rise_cap,rise_cap,g.cap _ j]

theorem inv (u : Iso A) : Relation S T D A⁻¹ := by
  constructor
  · intro J; rw [← g.inputs,twice]
  · intro J y; rw [← g.cap _ (g.legal y),twice]
  · letI : Invertible (turn K D) := ⟨turn K D,turn_twice ..,turn_twice ..⟩
    rw [← Matrix.mul_left_inj_of_invertible (turn K D)]
    rw [Matrix.mul_assoc,← g.coord,← Matrix.mul_assoc,nonsing_inv_mul _ u.unit,Matrix.one_mul,
      Matrix.mul_assoc,turn_twice,Matrix.mul_one]

theorem iso (u : Iso A) (s : Iso S.map) : Iso T.map := by
  have e := (u.mul s).mul (turn_iso K D)
  rwa [g.coord,Matrix.mul_assoc,turn_twice,Matrix.mul_one] at e

theorem safe (s : S.Safe) (u : Preserves T.q S.q A) : T.Safe := by
  refine ⟨g.iso u.toIso s.iso,fun J j E e => ?_⟩
  have k := g.legal j
  have v := (s.bound _ k).map (s.plane _) u
  rw [← g.cap _ k,twice] at v
  exact v E (((g.state _).test _).mpr (by rw [twice]; exact e))

theorem exact (u : Preserves T.q S.q A) (j : S.legal J) (e : S.Exact J P) :
    T.Exact (J ∆ D) (lead (price T.q) (price S.q) A * P) := by
  unfold Exact
  rw [g.cap _ j]
  exact Layer.move e u (g.state _)

theorem target (u : Preserves T.q S.q A) (p : S.offers P) :
    T.offers (lead (price T.q) (price S.q) A * P) := by
  obtain ⟨J,j,e⟩ := p
  exact ⟨_,(g.inputs J).mpr j,g.exact u j e⟩

theorem source (u : Preserves T.q S.q A) (p : T.offers R) :
    ∃ P, S.offers P ∧ Same (lead (price T.q) (price S.q) A * P) R := by
  obtain ⟨J,j,e⟩ := p
  have y := (g.inv u.toIso).exact u.inv j e
  have k := g.legal j
  have t := g.exact u k y
  rw [twice] at t
  exact ⟨_,⟨_,k,y⟩,Layer.unique t e⟩

theorem ordinary (u : Along T.q k S.q h l A) (w : 0 < l) (s : S.Ordinary) :
    T.Ordinary := by
  refine ⟨g.safe s.toSafe u.base,fun {J} j => ?_⟩
  have e := g.state (J ∆ D)
  rw [twice] at e
  exact e.even (u.even w (s.plane _) (s.even (g.legal j)))

theorem good (u : Along T.q k S.q h l A) (w : 0 < l) (s : S.Ordinary)
    (t : (S.rise h l).Good h) : (T.rise k l).Good k := by
  have y := g.rise k h l
  refine ⟨(g.ordinary u w s).rise k w.le,u.full w t.full ?_ ?_⟩
  · exact fun _ x => y.source u.high x
  · exact fun _ x => ⟨_,y.target u.high x,Same.refl _⟩

end Relation
end FastLDMI.Polar.Table
