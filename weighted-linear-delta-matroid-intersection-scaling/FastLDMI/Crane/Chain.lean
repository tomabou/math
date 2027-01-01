import FastLDMI.Crane.Index

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}


theorem ascent (n : S.hub i ≠ h) : (way S h).level i = S.height i - 1 := if_neg n

theorem flat (n : S.hub i = h) : (way S h).level i = 0 := if_pos n

theorem possible (m : ghost S h i) (s : S.hub i = S.hub j)
    (v : S.height i = S.height j + 1) : (way S h).follows i j := by
  have a := m.2
  refine ⟨s,?_⟩
  rw [ascent m.1,ascent (s ▸ m.1)]
  omega

include w
theorem positive (n : S.hub i ≠ i) : 0 < S.height i :=
  Nat.pos_of_ne_zero (mt (tall (w:=w) _).mp n)

theorem by_level (m : S.hub i ≠ h) (a₁ : S.hub i ≠ i) (a₂ : S.hub j ≠ j)
    (s : S.hub i = S.hub j) (l₁ : (way S h).level i = (way S h).level j) : i = j := by
  have o := positive (w:=w) a₁
  have z := positive (w:=w) a₂
  rw [ascent m,ascent (s ▸ m)] at l₁
  exact unique (w:=w) s (by omega)

theorem predecessor (v : ghost S h i) :
    ∃ j, S.hub i = S.hub j ∧ S.height i = S.height j + 1 := by
  have g := v.2
  obtain ⟨j,_,m,e⟩ := w.packed i (by rw [w.all];simp) (S.height i-1) (by omega)
  exact ⟨j,m.symm,by omega⟩

namespace Plan
include t

theorem pred_out (y : Fin l.length) : S.hub (r y) ≠ h :=
  fun n => (high (t:=t) y).1 ((t.prev y).1.trans n)

theorem pred_arm (y : Fin l.length) : S.hub (r y) ≠ r y := by
  intro n
  have e := (tall (w:=w) _).mpr n
  have m := (high (t:=t) y).2
  have p := (t.prev y).2
  omega

theorem pred_inj : Function.Injective r := by
  intro y z eq
  have u := t.prev y
  rw [eq] at u
  exact t.nodup.get_inj_iff.mp (unique (w:=w) (u.1.trans (t.prev z).1.symm)
    (u.2.trans (t.prev z).2.symm))

theorem follows (n : S.hub i ≠ i) :
    (way S h).follows (l.get y) i ↔ i = r y := by
  have e := possible (high (t:=t) y) (t.prev y).1 (t.prev y).2
  refine ⟨fun p => ?_,fun k => k.symm ▸ e⟩
  exact by_level (w:=w) (h:=h) (fun j => (high (t:=t) y).1 (p.1.trans j)) n
    (pred_arm (w:=w) (t:=t) y) (p.same e).1 (p.same e).2

theorem remote (y : Fin l.length) (i : U) : S.hub i ≠ r y := by
  intro e
  apply pred_arm (w:=w) (t:=t) y
  rw [← e,w.fixed]

theorem distinct (y : Fin l.length) : hub S l (inl (r y)) ≠ inr y := by
  rw [hub_left]
  by_cases m : r y ∈ l
  · obtain ⟨z,u,b⟩ := tag_ghost (S:=S) m
    rw [b];intro g
    rw [inr.inj g] at u
    have d := (t.prev y).2
    rw [u] at d;omega
  rw [tag_low m];exact Sum.inl_ne_inr

end Plan

end
end FastLDMI.Crane
