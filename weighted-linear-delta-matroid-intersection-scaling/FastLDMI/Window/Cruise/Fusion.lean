import FastLDMI.Window.Cruise.Drift

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}



theorem add_forward (w : ∀ i, m (m i) = m i) (f g : V → K) :
    (Carry.pending m (f+g)).forward = (Carry.pending m f).forward * (Carry.pending m g).forward := by
  have z (i : V) (_ : (Carry.pending m g).rate i ≠ 0) :
      (Carry.pending m f).rate ((Carry.pending m g).group i) = 0 := by simp [Carry.pending,Decision.rate,w]
  rw [Carry.fusion z,Decision.forward]
  congr 1
  ext i j
  by_cases p : m j = i
  · subst i
    by_cases q : m j = j <;> simp [Decision.mix,Carry.pending,Decision.rate,q]
  simp [Decision.mix,Carry.pending,p]

theorem add_transformed (w : ∀ i, m (m i) = m i) (f g : V → K) (A : Matrix V V K) :
    (Carry.pending m (f+g)).transformed A =
      (Carry.pending m f).transformed ((Carry.pending m g).transformed A) := by
  have e (f : V → K) : (Carry.pending m f).Coherent := w
  have k : (Carry.pending m (f+g)).back = (Carry.pending m g).back * (Carry.pending m f).back := by
    rw [← (e _).inv,add_forward w,Matrix.mul_inv_rev,(e _).inv,(e _).inv]
  simp only [Decision.transformed,k,Matrix.transpose_mul,Matrix.mul_assoc]

theorem identity (m : V → V) (B : Matrix V V K) :
    (Carry.pending m (0:V → K)).transformed B = B := by
  simp only [Decision.transformed,Decision.back,Carry.zero_mix,sub_zero,
    Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

namespace Shear
variable (σ : Shear m a f)
include σ

theorem same_rate : (Carry.pending m f).rate = f := by
  ext i
  by_cases n : f i = 0
  · simp [Decision.rate,Carry.pending,n]
  simp [Decision.rate,Carry.pending,(σ n).2]

theorem mix : (cruise m a f).mix = (Carry.pending m f).mix := by
  simp only [Decision.mix,σ.rate,σ.same_rate]
  rfl

theorem forward : (cruise m a f).forward = (Carry.pending m f).forward := by
  rw [Decision.forward,σ.mix];rfl

theorem mat (B : Matrix V V K) :
    (cruise m a f).transformed B = (Carry.pending m f).transformed B := by
  simp only [Decision.transformed,Decision.back,σ.mix]

end Shear

end Cruise

end
end FastLDMI.Gliding
