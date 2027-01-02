import NR15.Root.CarrierKeep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}

def rate (m t Z p q : ℕ) := (t+1)*(p*(2*Z+2)) + m*(q*(Z+2))

theorem rate_add (m t Z p q r w : ℕ) :
    rate m t Z (p+r) (q+w) = rate m t Z p q + rate m t Z r w := by
  unfold rate; ring

variable (b : Sized χ S y Z)
include b

theorem Sized.full_fee : bulk y + 1 ≤ S.card*(2*Z+1) := by
  have d := Nat.mul_le_mul_right Z
    (show S.card+1 ≤ S.card*2 by have := b.len; omega)
  rw [Nat.mul_assoc] at d
  rw [Nat.mul_add,Nat.mul_one]
  unfold bulk
  have h := b.len
  have u := b.full
  omega

theorem Sized.small : sideFee y m ≤ m*((dark χ S).card*(Z+2)) := by
  unfold sideFee
  split
  · exact Nat.zero_le _
  next h =>
    apply Nat.mul_le_mul_left
    have x := mt decide_eq_true h
    have y₀ := b.tiny
    have a := b.black
    rw [Nat.mul_add]
    unfold light
    omega

theorem Sized.rate (t : ℕ) :
    t*(bulk y+1)+1 ≤ (t+1)*(S.card*(2*Z+2)) := by
  have h := b.full_fee
  have g := Nat.mul_le_mul_left t h
  have d := b.len
  rw [Nat.add_mul,one_mul,show 2*Z+2=2*Z+1+1 from rfl,Nat.mul_add S.card _ 1,
    Nat.mul_one,Nat.mul_add t _ S.card]
  omega

theorem Sized.sweep (m : ℕ) (s : Stack) :
    sweepFee y m s+1 ≤ Carrier.rate m s.1 Z S.card (dark χ S).card := by
  simpa only [sweepFee,Carrier.rate,add_assoc,add_left_comm,add_comm] using
    Nat.add_le_add (b.rate s.1) (b.small (m:=m))

theorem Sized.spread (t : ℕ) :
    spreadFee y t+1 ≤ Carrier.rate 0 t Z S.card (dark χ S).card := by
  simpa only [spreadFee,Carrier.rate,Nat.zero_mul,add_zero] using b.rate t

end NR15.Root.Carrier
