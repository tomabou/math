import NR53.Schedule

/-! A fixed challenger need only be free. At a shortest augmentation,
the remaining gain times the current distance grows by at most the
gain in the step times the distance of that challenger. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {B J K H D : Selection p} {S T U : Selection r} {d v q t L P : ℕ}

theorem Window.against (w : Window A J S K T d v) (B : Selection p) (y : Free A D) :
    (D.card-J.card)*d ≤ distance B J + distance B D := by
  have t := distance_triangle J B D
  rw [show distance J B = distance B J by unfold distance; omega] at t
  exact (endpoint_lower w.ends.1 y w.shortest).trans t

theorem Window.progress (w : Window A J S K T d v) (B : Selection p)
    (y : Free A D) (g : K.card ≤ D.card) :
    (D.card-K.card)*distance B K ≤
      (D.card-J.card)*distance B J + v*distance B D := by
  have a := w.against B y
  have e : D.card-J.card = D.card-K.card+v := by have := w.ends.2.2.1; omega
  rw [e,add_mul] at a
  have b := distance_triangle B J K
  rw [w.distance_eq] at b
  rw [e]
  calc
    _ ≤ (D.card-K.card)*(distance B J+v*d) := Nat.mul_le_mul_left _ b
    _ = (D.card-K.card)*distance B J + v*((D.card-K.card)*d) := by ring
    _ ≤ (D.card-K.card)*distance B J + v*(distance B J+distance B D) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = _ := by ring

theorem Window.jump (w : Window A J S K T d v) (n : distance B J ≤ L)
    (y : Free A D) (g : K.card ≤ D.card) :
    distance B K ≤ 2*L + distance B D := by
  have a := w.against B y
  have b := distance_triangle B J K
  rw [w.distance_eq] at b
  have c := Nat.mul_le_mul_right d (show v ≤ D.card-J.card by have := w.ends.2.2.1; omega)
  omega

theorem Tour.rivalProgress (a : Tour A B L P J S K T q t)
    (y : Free A D) (g : K.card ≤ D.card) :
    (D.card-K.card)*distance B K ≤ (D.card-J.card)*distance B J +
      (K.card-J.card)*distance B D := by
  induction a with
  | done => simp
  | @step J K H S T U d v q t _ w _ tail ih =>
    have k := tail.ends.2.2.1
    have m := w.progress B y (k.trans g)
    rw [show H.card-J.card = v+(H.card-K.card) by have := w.ends.2.2.1; omega,add_mul]
    exact (ih g).trans ((Nat.add_le_add_right m _).trans (by rw [add_assoc]))

end NR53.Ordinary
