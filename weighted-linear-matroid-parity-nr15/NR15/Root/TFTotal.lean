import NR15.Root.TFIssue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

theorem book (χ : I → Bool) (G : Finset I) (a : d ≤ n+2) (b : logFactor (sz+1) ≤ n) :
    Partition.due χ G + (allowance χ G d n univ + terminal χ G d) ≤
      charge χ G d n := by
  have t := (Partition.log_positive _).trans b
  have l : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have c : 20 * (n+1) ≤ 40*n^3 := by omega
  have f : 2*d+1+1600*(logFactor (sz+1)+4+1) ≤ 20000*n^3 := by omega
  have v := Nat.mul_le_mul_right (mass G χ) f
  have w := Nat.mul_le_mul c ((Nat.le_succ _).trans (Partition.full_size χ G))
  have r := Nat.mul_le_mul (Nat.mul_le_mul_left 41000000 (Nat.pow_le_pow_left b 3))
    (le_refl (mass G χ))
  rw [Partition.due,allowance,seats,high,card_univ,outside,terminal,charge]
  linarith only [v,w,r,Nat.zero_le (n^3*mass G χ)]

theorem external (χ : I → Bool) (G : Finset I) (a : d ≤ n+2)
    (b : logFactor (sz+1) = n) :
    charge χ G d n + 1 ≤ fee G χ sz := by
  have t := (Partition.log_positive _).trans_eq b
  have p := Partition.full_size χ G
  have v : Loom.quota G * R χ ≤ mass G χ :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_left ..)
  have r : 1 ≤ mass G χ := by omega
  have x : charge χ G d n ≤ (42000000 + 170000000*(n+2)) * mass G χ * n^3 := by
    rw [charge,Nat.add_mul _ _ (mass G χ)]
    apply Nat.mul_le_mul_right
    apply Nat.add_le_add_left
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ a) v
  have z : n^3 ≤ n^6 := Nat.pow_le_pow_right t (by decide)
  have w : n^4 ≤ n^6 := Nat.pow_le_pow_right t (by decide)
  have q : 1 ≤ mass G χ * n^6 := Nat.mul_pos r (Nat.pow_pos t)
  rw [fee,scale,b]
  linarith only [x,Nat.mul_le_mul_left (mass G χ) z,
    Nat.mul_le_mul_left (mass G χ) w,q]

end NR15.Root.TF
