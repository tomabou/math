import NR15.Root.TaxDeposit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {h : I → I} {ρ : I → ℕ} {φ : ℕ → I}
  {v : Port.View F} {B : Gate.Board} {D : Port.Factors F} {z : Carrier.Notes F}
  {R : Finset ℕ} {i j k l m n t b : ℕ} {mask : Mem Bool}
open Hall Pipe Display

open Stroll
variable {N Q R₀ L X p q Y : ℕ}
structure Space (M N Q R L : ℕ) : Prop where
  expand : 16*(logFactor M+3) ≤ L
  white : M*L ≤ N
  ink : R*L ≤ Q

variable (cost : Space n N Q R₀ L)
include cost
theorem Space.room : 2*n+4*(n*(logFactor n+2)) ≤ N := by
  have x := (Nat.mul_le_mul_left n cost.expand).trans cost.white
  nlinarith only [x,Nat.zero_le n, Nat.zero_le (n*logFactor n)]
theorem Space.length : 2*n ≤ N := (Nat.le_add_right ..).trans cost.room
theorem Space.limit : 7*R₀ + 3*(2*R₀*(logFactor n+2)) ≤ R₀*L := by
  have x := Nat.mul_le_mul_left R₀ cost.expand
  nlinarith only [x,Nat.zero_le R₀, Nat.zero_le (R₀*logFactor n)]
theorem Space.dark : 7*R₀ + 3*(2*R₀*(logFactor n+2)) ≤ Q := cost.limit.trans cost.ink
theorem Space.pay : 4*R₀ ≤ Q := by have := cost.dark; omega
theorem Space.simple : N ≤ N*L := Nat.le_mul_of_pos_right _ (by have := cost.expand;omega)

omit cost
theorem deposit (G H : ℕ) (u : Place I F)
    (f : p ≤ N) (g : q ≤ Q)
    (s : Decay.left h u.S u.V u.e ≤ N) (d : Decay.right h χ u.S u.V u.e ≤ Q) :
    Haul.cost (Band.kit N Q G H) p q + 2*Haul.cost (Band.kit N Q G H)
      (Decay.left h u.S u.V u.e) (Decay.right h χ u.S u.V u.e) ≤ 15*(N*Q) := by
  have a := Haul.cost_step (Band.kit N Q G H) f g
  have b := Haul.cost_step (Band.kit N Q G H) s d
  refine le_trans (Nat.add_le_add a (Nat.mul_le_mul_left 2 b)) ?_
  change (4*Q*N+N*Q)+2*(4*Q*N+N*Q) ≤ _
  exact le_of_eq (by ring)

end NR15.Root.Board.Begin
