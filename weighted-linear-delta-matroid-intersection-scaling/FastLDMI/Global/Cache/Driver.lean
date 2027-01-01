import FastLDMI.Global.Cache.Board

/-! # Capacity verification for every local and matrix operation -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


theorem padded_log (h : 0 < k) (t : k ≤ pad N*N) : k.log2+1 ≤ 2*pad N := by
  apply (Nat.log2_lt h.ne').mpr
  have z : N < 2^pad N := (bits_cover N).trans_le
    (Nat.pow_le_pow_right (by decide) (by have := pad_bits N;omega))
  rw [two_mul,pow_add]
  exact t.trans_lt ((Nat.mul_lt_mul_of_pos_left z (pad_pos N)).trans_le
    (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))

theorem padded_square (x : k ≤ pad N*N) (y : N ≤ M^2) : k ≤ (pad N*M)^2 := by
  rw [mul_pow]
  exact x.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) y)

theorem padded_depth (M N : ℕ) :
    (largeLimit N+2)*M + M ≤ 2*pad N*(pad N*M) := by
  rw [← Nat.succ_mul,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact (show largeLimit N+2+1 ≤ pad N by have := pad_limit N;omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (pad_pos _)))

theorem configured (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u d₀) :
    Config q.kernels.thin K (Depot.axis (both m i) (fan N)) (Redo.slots 1)
      (pad N*d₀.M) 1 (fuel q N) (fan N+150) (2*pad N) (bands (bits N)) := by
  have a : (both m i).len ≤ N := by have := h.size.large;omega
  have b : 0 < (Depot.axis (both m i) (fan N)).len := h.size.pos.trans_le (enough a)
  have t := (Nat.le_add_right ..).trans (length_bound a h.pos)
  have g := Nat.mul_pos (pad_pos N) d₀.large
  exact ⟨g,padded_square t h.size.cover,by simp,by decide,Nat.one_le_pow _ _ g,
    supply q h.size.height K,by omega,padded_log b t,fun _ v => present v,
    (bands_len _).trans (by have := pad_bits N;omega)⟩

theorem verified (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u d₀) : (rig q K h).Verified := by
  have a : (both m i).len ≤ N := by have := h.size.large;omega
  have room := enough a
  have t : Fintype.card (Point m i) ≤ N := (both m i).length_eq.symm.le.trans a
  have s : Depot.Stock (fan N) (allocate (both m i) N).val.1 := by
    rw [allocate_val];exact Depot.adequate .. 
  have l : Menu (bands (bits N)) (allocate (both m i) N).val.2 := by
    rw [allocate_val];exact menu _
  exact ⟨⟨s,configured q K h,l,room,a.trans (bits_cover _).le⟩,
    ⟨room,s,covers t,working K a⟩,padded_depth d₀.M N⟩

end SizePlan

end
end FastLDMI.Global.Cache
