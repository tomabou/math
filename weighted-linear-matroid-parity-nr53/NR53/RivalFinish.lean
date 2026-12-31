import NR53.RivalWalk
import NR53.Route

/-! The answer may include the final, unreflected window. Its distance is
bounded even in that case. Both ordinary cutoff services use this loop. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {B J K H D : Selection p} {S T U : Selection r} {d v q t L P : ℕ}

def Competes (A : Mat F r p) (B : Selection p) (L : ℕ) (K : Selection p) : Prop :=
  ∀ D, Free A D → K.card ≤ D.card →
    (D.card-K.card)*distance B K ≤ (K.card-B.card)*distance B D ∧
    distance B K ≤ 2*L+distance B D

theorem Tour.competes (a : Tour A B L P B S J T q t)
    (l : K = J ∨ ∃ d v, Window A J T K U d v) : Competes A B L K := by
  intro D y g
  obtain rfl|⟨d,v,w⟩ := l
  · refine ⟨by simpa only [distance_self,mul_zero,zero_add] using a.rivalProgress y g,?_⟩
    have := a.ends.2.2.2.2.2
    omega
  · have kg := w.ends.2.2.1
    have j := a.ends.2.2.1
    have c := a.rivalProgress y (by omega)
    rw [distance_self,mul_zero,zero_add] at c
    refine ⟨(w.progress B y g).trans ?_,w.jump a.ends.2.2.2.2.2 y g⟩
    rw [show K.card-B.card = J.card-B.card+v by omega,add_mul]
    exact Nat.add_le_add_right c _

namespace Route
variable {x : Input F} {b : Answer}

def Last (x : Input F) (z : Cursor) :=
  z.2.2 = z.2.1 ∨ ∃ d v, Window x.matrix (pairsAt x z.2.1) (unitsAt x z.2.1)
    (pairsAt x z.2.2) (unitsAt x z.2.2) d v

theorem last_window (h : Valid (x,b)) (p : 0 < x.rows) (f : Service F) (L j : ℕ) :
    Last x (path f x b L j) := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    let z := path f x b L j
    change Last x (step f x b L z)
    by_cases e : z.1 = true
    · rw [step,ite_eq_left e]; exact ih
    have a := (travelled h p f L j).choose_spec.choose_spec.1
    have u := f.gives x z.2.1 p a.valid
    rw [step,ite_eq_right e,offer]
    split
    · obtain ⟨_,id,_⟩|⟨w,_⟩ := u
      · exact Or.inl id
      · exact Or.inr ⟨_,_,w⟩
    · exact Or.inl rfl

theorem competes (h : Valid (x,b)) (p : 0 < x.rows) (f : Service F) (L : ℕ) :
    Competes x.matrix (pairsAt x b) L (pairsAt x (output f x b L)) := by
  obtain ⟨_,_,a,_⟩ := travelled h p f L x.rows
  apply a.tour.competes (U := unitsAt x (output f x b L))
  exact (last_window h p f L x.rows).imp (congrArg (pairsAt x)) id

end Route

end NR53.Ordinary
