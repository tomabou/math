import FastLDMI.DTree.Probe
import FastLDMI.Frontier.Tests

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Transport of a computed test and its response

The vector is a particular point on the line. Keeping it in the
invariant makes a normalization operation unnecessary at the parent.
-/

structure Meets (Q : Rep V K) (h : V) (r v : V → K) : Prop where
  test : Tests Q h r
  hit : r ⬝ᵥ v ≠ 0
  point : On Q (put (flat h) v 0)

namespace Meets

variable {Q R : Rep V K} {v w : V → K} {L : Matrix V V K}

theorem mk' {x : H V → K} (test : Tests Q h r)
    (hit : r ⬝ᵥ v ≠ 0) (p : On Q x) (e : X h x = v) (b : Y h x = 0) :
    Meets Q h r v := by
  have m : x = put (flat h) v 0 := pair_xy h _ _
    (e.trans (top_put ..).symm) (b.trans (bot_put ..).symm)
  exact ⟨test,hit,m ▸ p⟩

theorem same (m : Meets Q h r v) (d : Same Q R) : Meets R h r v :=
  ⟨(d.tests ..).mp m.test,m.hit,(d.on_iff _).mp m.point⟩

theorem move (u : IsUnit L.det) (m : Meets Q h (r ᵥ* L) v) :
    Meets (Frontier.route h i L * Q) i r (L *ᵥ v) := by
  apply mk' ((Frontier.route_test u ..).mpr m.test)
    (by rw [dotProduct_mulVec]; exact m.hit) (m.point.map _)
  · rw [Frontier.route_X,X,top_put]
  rw [Frontier.route_Y,Y,bot_put,mulVec_zero]

theorem narrow (m : Meets Q h r v) (p : On Q (put (flat h) w 0)) (z : w ≠ 0) :
    ∃ c : K, v = c • w := by
  have u : r ⬝ᵥ w ≠ 0 := by
    intro a
    have q := m.test _ p (bot_put ..) (by rw [X,top_put,a])
    exact z (by rw [← top_put (flat h) w 0,q,top_zero])
  let t := (r ⬝ᵥ v) / (r ⬝ᵥ w)
  have e := m.test _ (m.point.sub (p.smul t))
  have b : Y h (put (flat h) v 0 - t • put (flat h) w 0) = 0 := by
    change Y h (put (flat h) v 0) - t • Y h (put (flat h) w 0) = 0
    rw [Y,bot_put,Y,bot_put,smul_zero,sub_zero]
  have c : X h (put (flat h) v 0 - t • put (flat h) w 0) = v - t • w := by
    change X h (put (flat h) v 0) - t • X h (put (flat h) w 0) = _
    rw [X,top_put,X,top_put]
  have j := e b (by rw [c,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    show t * (r ⬝ᵥ w) = _ from div_mul_cancel₀ _ u,sub_self])
  exact ⟨t,sub_eq_zero.mp (by rw [← c,j]; rfl)⟩

theorem rise {q : V → ℤ} {d l : ℤ} {S : Rep V K}
    (m : Meets Q h r v) (p : Plane S) (e : Polar.Even S) (u : Layer S q d Q) (j : 0 < l) :
    ∃ R, Layer S (grow q h l) (d + shift V l) R ∧ Ray h v R := by
  obtain ⟨J,i,k,t⟩ := m.test.has_single u.plane (u.even e)
  obtain ⟨R,w,a⟩ := rises p u e j t k
  obtain ⟨s,b⟩ := (u.test _).mp t
  have z := (u.at_graph s b).of_on (stem_on k (tight_alt (s.alt p) _))
  obtain ⟨c,u'⟩ := m.narrow z a.ne
  have n : c ≠ 0 := by
    intro y
    apply m.hit
    rw [u',y,zero_smul,dotProduct_zero]
  exact ⟨R,w,u'.symm ▸ a.rescale w.plane n⟩

end Meets

end
end FastLDMI.DTree
