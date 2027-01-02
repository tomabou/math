import NR53.OnePay
import NR53.Limits

/-! Entry and exit conditions for each call of the ordinary loop.
The last block may cross the distance cutoff, in which case no new
coordinate array is requested. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}

theorem Tour.snoc (h : Tour A B L P J S K T q t) (w : Window A K T R U d m)
    (fill : size P d ^ 2 ≤ m ∨ Lower A R U (d+1))
    (near : distance B R ≤ L) :
    Tour A B L P J S R U (q+size P d) (t+m*(d+1)) := by
  induction h with
  | done a e =>
    simpa using Tour.step e w fill (Tour.done w.ends.2.1 near)
  | @step J K H S T V n a i j z u f h ih =>
    rw [Nat.add_assoc,Nat.add_assoc (a*(n+1))]
    exact Tour.step z u f (ih w)

abbrev Fragment := ℕ × ℕ × Answer

def width (y : Fragment) := y.2.1 * (y.1+1)

def Offers (P : ℕ) (x : Input F) (u : Answer) (y : Fragment) :=
  (y.1 = 0 ∧ y.2.2 = u ∧ Best (x,u)) ∨
    (Window x.matrix (pairsAt x u) (unitsAt x u) (pairsAt x y.2.2) (unitsAt x y.2.2)
      y.1 y.2.1 ∧ (size P y.1 ^ 2 ≤ y.2.1 ∨
        Lower x.matrix (pairsAt x y.2.2) (unitsAt x y.2.2) (y.1+1)))

structure Service (F : Type) [Field F] where
  capacity : ℕ → ℕ
  pos : ∀ {r}, 0 < r → 0 < capacity r
  run : State F → Fragment
  gives : ∀ (x : Input F) (u : Answer), 0 < x.rows → Valid (x,u) → Offers (capacity x.rows) x u (run (x,u))

namespace Route
variable {x : Input F} {u v : Answer} {y : Fragment}

structure Exit (x : Input F) (u : Answer) (L : ℕ) (v : Answer) : Prop where
  valid : Valid (x,v)
  units : unitsAt x v ⊆ unitsAt x u
  goal : Best (x,v) ∨ L ≤ distance (pairsAt x u) (pairsAt x v)
  gain : (pairsAt x u).card ≤ (pairsAt x v).card
  strict : (pairsAt x v).card = (pairsAt x u).card → v = u

theorem Exit.best (e : Exit x u x.rows v) : Best (x,v) := by
  rcases e.goal with h|z
  · exact h
  have c : distance (pairsAt x u) (pairsAt x v) ≤
      (pairsAt x u).card+(pairsAt x v).card := by
    have := distance_card (pairsAt x u) (pairsAt x v); omega
  intro K w
  change K.card ≤ (pairsAt x v).card
  have : 2*K.card ≤ x.rows := w.card_le
  have := e.gain
  omega

end Route

end NR53.Ordinary
