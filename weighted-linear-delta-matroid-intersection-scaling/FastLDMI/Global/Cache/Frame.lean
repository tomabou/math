import FastLDMI.Global.Cache.Lines

/-! # Dimension bounds for a single call -/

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


variable (h : Geometry m i N u d₀)
include h

theorem count : Fintype.card (Point m i) ≤ N := (Nat.le_add_right ..).trans h.room_axis
theorem in_limit : (both m i).len + 1 ≤ N := by have := h.size.large;omega
theorem expanded : (Depot.axis (both m i) (fan N)).len+1 ≤ pad N*N :=
  (Nat.le_succ _).trans (length_bound ((Nat.le_succ _).trans (in_limit h)) h.pos)

theorem strata : Lineup.strata (Fintype.card (Point m i)) ≤ pad N := by
  have g := bit_bound (count h)
  have l := pad_bits N
  unfold bits Lineup.strata at *
  omega

theorem depth : (largeLimit N+2)*d₀.M+d₀.M+1 ≤ pad N*d₀.M := by
  have k := Nat.mul_le_mul_right d₀.M (pad_limit N)
  have p := d₀.large
  simp only [Nat.add_mul] at k ⊢
  omega

theorem common (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K] :
    let r := rig q K h
    Lineup.overhead r.device r.β r.R (r.height+r.M) ≤
      lines (pad N) (rate q N)*N^2 := by
  have a := first h.pos (count h) (expanded h)
  have b := second (U:=rate q N) h.size.height (count h) (pad_fan N) (strata h)
  have c := third h.size.height (count h) (pad_fan N) (depth h)
  have d := last (count h) (pad_fan N) (expanded h) (strata h)
  have z := Nat.add_le_add (Nat.add_le_add a b) (Nat.add_le_add c d)
  rw [← add_mul _ _ (N^2),← add_mul _ _ (N^2),← add_mul _ _ (N^2)] at z
  exact z

theorem scalar (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K] :
    (rig q K h).overhead ≤ 600*(pad N)^2*N := by
  have a := allocate_time (in_limit h)
  have b := in_limit h
  have c := h.terms
  have p := h.pos
  have t : N ≤ (pad N)^2*N := Nat.le_mul_of_pos_left _ (Nat.pow_pos (pad_pos _))
  change (allocate (both m i) N).time + 250 + 50*(both m i).len +
    25*(Tier.Emit.ordinal (Numeric.Entry.Code.width m i)).len ≤ _
  rw [Nat.mul_assoc] at a
  rw [Nat.mul_assoc 600]
  rw [Tier.Emit.ordinal_len]
  omega

theorem dollars (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K] :
    let r := rig q K h
    r.readCost ≤ (600*(pad N)^2 + 150)*N^2 := by
  rw [add_mul]
  exact Nat.add_le_add ((scalar h q K).trans
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (in_limit h) 2))

end SizePlan

end
end FastLDMI.Global.Cache
