import FastLDMI.Spool.Chain

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spool
open Shear Pulse Parcel
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}
variable {H : Matrix V W K} {o : V} {q' : V → ℤ} {c : W → K}
variable [DecidableEq K]
variable {S : State V W K} {Z : List (Move V K)} {e : Move V K}

def charge (M a m β R p b : ℕ) := 22000*β*R*allowance M a m b R p

theorem reserve (o : 1 ≤ M) (g : 1 ≤ β) (s : 1 ≤ R) (t : b ≤ R*M)
    (a m p : ℕ) :
    3+b*(87+7*M^2+7*(3*M^2)+91*b+20*(3*M^2)*(R+p))+1+
      (2+1+(2+1+21000*β*allowance M a m b R p)) ≤ charge M a m β R p b := by
  have l : M ≤ M^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ o
  have r : 1 ≤ R*M^2 := Nat.mul_pos s (o.trans l)
  have h := Nat.mul_le_mul_left b (t.trans (Nat.mul_le_mul_left R l))
  have i := Nat.mul_le_mul_left (M^2*p) t
  have j := Nat.mul_le_mul_left (M^2*b) s
  have e := Nat.mul_le_mul_left b r
  have z : 3+b*(87+7*M^2+7*(3*M^2)+91*b+20*(3*M^2)*(R+p))+7 ≤
      1000*R*allowance M a m b R p := by
    unfold allowance
    linarith only [h,i,j,e,r,Nat.zero_le (R*M^2*b),Nat.zero_le (M^2*R*M*p),
      Nat.zero_le (R*R*M^2*min a m)]
  have z₁ := z.trans (Nat.le_mul_of_pos_left _ g)
  have z₂ := Nat.le_mul_of_pos_left (21000*β*allowance M a m b R p) s
  unfold charge
  linarith only [z₁,z₂]

theorem overall (F : Frame T K v w C M a m β R) (b : Z.length ≤ R*M)
    (y : Chain C Z q f) (t : ∀ i, f i ≤ R+p) (A : Matrix V W K) :
    (stack v w A Z).time+1+(2+1+(2+1+21000*β*allowance M a m Z.length R p)) ≤
      charge M a m β R p Z.length := by
  refine le_trans ?_ (reserve F.shape.side F.fuel.pos (by have := F.bits;omega) b a m p)
  have x := F.base
  have u := F.rows.trans (Nat.mul_le_mul_left _ F.shape.hi)
  refine Nat.add_le_add_right (Nat.add_le_add_right ((stack_le y t v w A).trans ?_) _) _
  gcongr


end
end FastLDMI.Spool
