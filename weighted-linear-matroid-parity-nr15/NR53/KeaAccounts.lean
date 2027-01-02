import NR53.KeaPayment
import NR53.GrebePositions
import NR53.StemDescent

/-! The correlated two-pass output determines the entire nonlinear fee. Root overhead may be prepaid separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
section
open Matrix Finset Substitute Substitute.Pool
variable {F : Type} [Field F] {X Y : Pool F}
  {u n m N : ℕ} {s δ : ℝ}
variable {W : Type} {J K : Type*} {T : J → ℝ}
open Branch
variable [DecidableEq F] {A B : Type} {L : Requests F A IDs J}
  {R' : Requests F B IDs J} {D : J → Grid F} {p w : J → ℕ}

theorem joint_stake (a : 2 < s) (i : J) :
    L.reserve R' D (surcharge F a p w) (surcharge F a p w) i =
      unitFee s * w i * Pool.charges (p i) (L.pool i).n (R'.pool i).n
        (L.batch.both R'.batch D i) (excess (s-1)) := by
  simp only [Requests.reserve,Batch.Extra.total,surcharge,stake,Pool.charges,
    mul_add,mul_sum]
  rfl

theorem distribute (a : 2 < s) {o : Results F IDs} {k l v d : ℕ}
    (b : excess (s-1) u ≤ excess (s-1) l + excess (s-1) v)
    (c : excess (s-1) v + Pool.charges k n d o (excess (s-1)) ≤
        excess (s-1) (chosen k (collect k n o)).card) :
    Batch.load s * own s m N u +
      unitFee s*N*Pool.charges k n d o (excess (s-1)) ≤
    unitFee s*amount (s-1) m N l +
      stake s N (chosen k (collect k n o)).card := by
  have t := mul_le_mul_of_nonneg_left
    (show excess (s-1) u + Pool.charges k n d o (excess (s-1)) ≤
      excess (s-1) l + excess (s-1) (chosen k (collect k n o)).card by linarith only [b,c])
    (show 0 ≤ unitFee s * (N:ℝ) from mul_nonneg (unitFee_nn a) (by positivity))
  rw [own,← mul_assoc,← unitFee]
  unfold stake amount
  linarith only [t]

end

/-! Separate the input-dependent allocation from the charge computed from the actual output mask. -/
section
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels Pins
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {q : Stem F W J K} {goal : J ⊕ K → Return F → Prop}

structure Accounts (F : Type) (J K : Type*) where
  rows : J → ℕ
  width : J → ℕ
  prepaid : J → ℕ
  degree : J → ℕ
  base : J ⊕ K → ℝ
  tip : K → Return F

namespace Accounts
variable (z : Accounts F J K)

def localTime (s : ℝ) (i : J) :=
  own s (z.rows i) (z.width i) (max (z.prepaid i) (z.degree i))

def time (q : Stem F W J K) (s : ℝ) (i : J) (y : Return F) :=
  z.base (.inl i) + stake s (z.width i) (chosen (count (q.arg i)) y.2.2).card

def extra (q : Stem F W J K) (a : 2 < s) := surcharge F a (count ∘ q.arg) z.width

def staticBill (s : ℝ) (i : J) := unitFee s * amount (s-1) (z.rows i) (z.width i) (z.prepaid i)

def reach := Sum.elim z.width (fun _ : K => 0)

end Accounts

def slots (q : Stem F W J K) (i : J) (b : Bool) :=
  ∑ j : Fin ((q.pool i b).n), q.price i (q.key i b j.val)

variable {z : Accounts F J K}

end

end NR53.Recovery.Upper
