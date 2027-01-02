import NR15.Root.CargoFee

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F}
variable (c : Capped ε X r v χ S)
include c
local notation "fee" => bid (Prod.snd (Prod.fst v)) X χ S
local notation "Z" => TF.scale (Prod.snd (Prod.fst v))

theorem Capped.rate (p : t ≤ X) (b : n ≤ v.1.2) :
    Carrier.rate n t (Z) S.card (dark χ S).card ≤ fee := by
  have s := scale_one v.1.2
  have u : t+1 ≤ 2*X := by have := c.step;omega
  have x := Nat.mul_le_mul u (Nat.mul_le_mul_left S.card
    (show 2*(Z)+2 ≤ 4*(Z) by omega))
  have y := Nat.mul_le_mul b (Nat.mul_le_mul_left (dark χ S).card
    (show Z+2 ≤ 4*(Z) by omega))
  unfold Carrier.rate bid tariff
  refine le_trans (Nat.add_le_add x y) ?_
  have e : 0 ≤ Z*(X*S.card) := Nat.zero_le _
  have d : 0 ≤ Z*(v.1.2*(dark χ S).card) := Nat.zero_le _
  linarith only [e,d]

theorem Capped.m1 : 2*(S.card+1)*((dark χ S).card+1) ≤ fee := by
  have x := Nat.mul_le_mul (Nat.mul_le_mul_left 2
    (show S.card+1 ≤ 2*S.card by have := c.pos;omega))
    ((Nat.succ_le_succ c.small).trans c.cheap.1)
  have u := Nat.le_mul_of_pos_left (X*S.card) (scale_one v.1.2)
  linarith only [x,u,c.bound]

theorem Capped.partition : blockWork χ S ≤ fee := by
  have a : logFactor (S.card+1) ≤ logFactor (v.1.2+1) := logFactor_mono (Nat.succ_le_succ c.large.le)
  let l := logFactor (v.1.2+1)
  have u : Partition.level S.card + 1 ≤ 2*l := by
    have k := Partition.log_positive v.1.2
    have g := Partition.depth_le S.card
    unfold l;omega
  have e := Nat.mul_le_mul
    (Nat.mul_le_mul_right (max S.card 1) (Nat.mul_le_mul
      (Nat.mul_le_mul_left 20000000 (Nat.pow_le_pow_left a 2))
      ((Nat.succ_le_succ c.small).trans c.cheap.1))) u
  rw [max_eq_left (show 1 ≤ S.card from c.pos)] at e
  have p : 0 < l := Partition.log_positive _
  have y := Nat.mul_le_mul_right (X*S.card) (Nat.pow_le_pow_right p (show 3 ≤ 6 by decide))
  have h := c.bound
  unfold TF.scale at h
  have g := c.pos
  have z := c.step
  have b : 0 < l^6*(X*S.card) := by positivity
  unfold blockWork Partition.wage Partition.scale Partition.letter
  rw [max_eq_left (show 1 ≤ S.card from c.pos)]
  change _ + 1 ≤ _
  unfold l at *
  linarith only [e,y,h,b]

end NR15.Root.Cargo
