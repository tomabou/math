import FastLDMI.Window.Weak.Phase

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

variable [DecidableEq K]

theorem overhead (v : Axis V) (m : v.len ≤ N) (q : V → ℤ) (g : V → V) (t : Finset V) (b : ℕ) :
    (phase q t v.indices).cost + (rows v g t).time + 20 ≤
      110*(N+1)^2*Numeric.Dispatch.root b := by
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (phase_cost _ _ _) (rows_cost _ _ _)) _)
  rw [←show v.len = v.indices.length from rfl]
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Numeric.Dispatch.root_pos b))
  apply le_trans _ (Nat.mul_le_mul_left 110 (Nat.pow_le_pow_left
    (Nat.add_le_add_right m 1) 2))
  ring_nf;omega

theorem supply (N : ℕ) (p : Flight.Fleet β ε γ) :
    Service N (fare γ ε N) (program (V:=V) (K:=K) β) := by
  constructor
  intro v m P Y x L g t b θ h w e
  obtain ⟨c,a⟩ := e.active
  have z := phase_ok v a
  have k := rows_ok v g t
  obtain ⟨u,y⟩ := Flight.travel_ok p h (grant e k z) w
  have t₀ := overhead v h x.q g t b
  have j : charge N (fare γ ε N) b =
      Flight.rate γ ε N * (N+1)^2 * Numeric.Dispatch.root b +
      110*(N+1)^2*Numeric.Dispatch.root b := by
    unfold fare charge;ring
  refine ⟨success e k z (u.weaken (by rw [j];exact Nat.le_add_right _ _)),?_⟩
  simp only [program,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,
    Pulse.invoke_val,Pulse.invoke_time,Pulse.snd]
  rw [j]
  omega

end Weak

end
end FastLDMI.Gliding
