import Rank2.OnlineBristle.Prepare

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

open Meso.Delay
variable {p t u z h l : ℕ}
structure Request (A : Wire) (m p n a : ℕ) (I : Type) where
  Y : Memory m p
  O : Memory m p
  q : Handler m n p a
  M : Code A (Held m n p a)
  s : Sight A Y
  f : Tracks O Y
  book : Archive O
  e : I → Line m
  y : Bank A (Line m) Unit
  table : Bank A (Line m) I
  r : Select A (Bristle.Index Y)

variable [Fintype I]

noncomputable def Request.run (g : Request A m p n a I) (k : ℕ) :=
  OnlineShelf.pollOn g.q g.M g.s g.f g.book g.e g.y g.table g.r (Ballot.targets g.Y k)

structure Fresh (A : Wire) (Y : Memory m p) where
  wire : Wire
  panels : Y.nodes → Shelf (Both A wire) m

abbrev Finish (g : Request A m p n a I) (k c w : ℕ) :=
  ∀ x : Guard (Fresh A g.Y), ∀ w₀ : Wire, w₀ = x.spec.wire →
    Queue.Panels g.Y (Ballot.targets g.Y k) x.spec.panels c 2 →
    FF' (Reserve.pollOn g.f g.book (g.s.pull .fst) g.e (Bank.pull .fst g.y)
      (Bank.pull .fst g.table) x.spec.panels (Ballot.targets g.Y k))
      (Vote.view g.Y) c (w*(m+1))

@[macro_inline] def conclude {g : Request A m p n a I}
    (e : Finish g k c w) (x : Fresh A g.Y) (w₀ : Wire) (hw₀ : w₀ = x.wire)
    (z : Queue.Panels g.Y (Ballot.targets g.Y k) x.panels c 2) :
    FF' (Reserve.pollOn g.f g.book (g.s.pull .fst) g.e (Bank.pull .fst g.y)
      (Bank.pull .fst g.table) x.panels (Ballot.targets g.Y k))
      (Vote.view g.Y) c (w*(m+1)) :=
  Guard.call (P:=fun x : Fresh A g.Y =>
    ∀ w₀ : Wire, w₀ = x.wire → Queue.Panels g.Y (Ballot.targets g.Y k) x.panels c 2 →
    FF' (Reserve.pollOn g.f g.book (g.s.pull .fst) g.e (Bank.pull .fst g.y)
      (Bank.pull .fst g.table) x.panels (Ballot.targets g.Y k))
      (Vote.view g.Y) c (w*(m+1))) e x w₀ hw₀ z

def toll (u t z w : ℕ) := u+2*(t+10)+z+w+16

theorem toll_bound (m u t z w : ℕ) :
    u*(m+1)+(1+(z+grantCost t m+1)+1+(w*(m+1)+(m+1)+(1+1)+1)+1)+1+(m+1) ≤
      toll u t z w*(m+1) := by
  unfold toll grantCost
  have hz : z ≤ z*(m+1) := by rw [Nat.mul_succ];omega
  rw [Nat.add_mul (u+_+_+_),Nat.add_mul (u+_+_),Nat.add_mul (u+_),Nat.add_mul u]
  omega

end Rank2.OnlineBristle

