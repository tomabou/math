import NR15.Root.HeavyHinge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n r : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {x : TF.Request F} {G : Finset I} {ρ : I → ℕ} {a b : ℕ} {d : Bool}
local notation "sz" => Fintype.card I
local notation "unit" => insert i G
local notation "side" => univ \ insert i G

def due (χ : I → Bool) (G : Finset I) :=
  41000000 * (logFactor (Fintype.card I + 1))^3 * TF.mass G χ

theorem depth_le (n : ℕ) : level n ≤ logFactor (n+1) :=
  Nat.log_mono_right (by omega)
theorem charge_smaller (χ : I → Bool) (G : Finset I) (w : m ≤ Loom.quota G)
    (c : r ≤ R χ) : wage m r ≤ due χ G := by
  let L := logFactor (sz+1)
  let b := TF.mass G χ
  have i := log_positive sz
  have y : m ≤ sz := w.trans (Nat.sub_le ..)
  have t : level m + 1 ≤ 2*L := by
    have z : level m ≤ logFactor (sz+1) := Nat.log_mono_right (by omega)
    unfold L
    omega
  have u : (logFactor (m+1))^2 ≤ L^2 := Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) _
  have f : max m 1 ≤ Loom.quota G + 1 := max_le (by omega) (by omega)
  have r₀ : r * max m 1 ≤ b := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul f c).trans (Nat.le_add_left ..)
  have j : 1 ≤ b := Nat.le_add_left_of_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have a : 1 ≤ L^3 * b := Nat.mul_pos (Nat.pow_pos i) j
  unfold wage scale letter due
  rw [Nat.mul_assoc (20000000 * _) r]
  have k := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20000000 u) r₀) t
  change _ ≤ 41000000*L^3*b
  linarith only [k,a]

theorem pay_raw (χ : I → Bool) (G : Finset I) : 2*TF.mass G χ ≤ due χ G :=
  Nat.mul_le_mul_right _ (le_trans (by decide : 2 ≤ 41000000)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (log_positive _))))

theorem full_size (χ : I → Bool) (G : Finset I) : sz + 1 ≤ TF.mass G χ :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)

theorem heavy_m1 (w : T.card ≤ Loom.quota G) :
    2*(T.card+1)*((dark χ T).card+1) ≤ due χ G := by
  rw [Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left 2
    (le_trans (Nat.mul_le_mul (Nat.succ_le_succ w)
      (Nat.succ_le_succ (card_le_card (dark_le χ (subset_univ _))))) (Nat.le_add_left ..)))
    (pay_raw ..)

end NR15.Root.Partition
