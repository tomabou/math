import FastLDMI.Blocking.Pipe.Tier.Selected

/-! Constant-factor padding reserves space for both the epoch threshold and the physical input. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Epoch
namespace Schedule
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {π : Plan} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

def pad (n : ℕ) := 64*n-1

def size (z : Kit) (n G : ℕ) := sizes z (pad n) (64*G)
def slots (z : Kit) (n G : ℕ) := schedule z (pad n) (64*G)
def charge (z : Kit) (C n : ℕ) := C*scale z.depth (pad n)
def height (z : Kit) (n : ℕ) := depth z (pad n)

theorem padded (u : p+1 ≤ n) (g : 0 < G) :
    p ≤ pad n ∧ pad n+1 = 64*n ∧ 0 < 64*G := by unfold pad;omega

theorem capacity_bound (z : Kit) (n G : ℕ) : n ≤ (size z n G).capacity := by
  have e := (target_low z.pos (pad n)).1.trans
    ((scale_bounds z.pos _).1.trans_eq (capacity z (pad n) (64*G)).symm)
  unfold size
  unfold pad at *
  omega

theorem hits_bound (a : Supply z E C L) (g : 0 < G) (l : G ≤ n) :
    256*G ≤ (size z n G).successes := by
  have h := (hits a.valid.rates (pad n) (Nat.mul_pos (by decide : 0 < 64) g)).1
  unfold size
  unfold pad at *
  omega

theorem board (a : Supply z E C L) (h : p+1 ≤ n) (g : 0 < G) :
    Boarding.Room (size z n G) p (height z n) G := by
  obtain ⟨u,v,l⟩ := padded h g
  have b := Format.room a.valid.rates (pad n) l
  have m : min G (p+1) ≤ min (64*G) (pad n+1) := by omega
  have k : stake p ≤ stake (pad n) :=
    Nat.mul_le_mul u (Nat.add_le_add_right (Nat.log_mono_right u) _)
  exact ⟨b.even,b.height,b.rank,
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ u) k)
      (Nat.mul_le_mul_left _ m)).trans b.spare,m.trans b.bound⟩

theorem method (a : Supply z E C L) (g : 0 < G) (l : G ≤ n) (u : Useful n G M) :
    let d := size z n G
    let x := slots z n G
    let π := (plan E x d G).value
    Method d x z.kernels (charge z C n) π M ∧ Tolerable d (lengthCharge π M) G := by
  have e := Nat.mul_pos (by decide : 0 < 64) g
  exact picked u g l (capacity_bound z n G) (hits_bound a g l)
    (operational a.valid.rates (pad n) e) (fast a _ e)

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
