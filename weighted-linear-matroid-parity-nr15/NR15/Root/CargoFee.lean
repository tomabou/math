import NR15.Root.Cargo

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
structure Capped (ε : ℝ) (X r : ℕ) (v : Desk F) (χ : I → Bool)
    (S : Finset I) : Prop extends Capacity ε X r v where
  large : S.card < v.1.2
  small : (dark χ S).card ≤ r
  live : S.Nonempty

variable (c : Capped ε X r v χ S)
include c
local notation "fee" => bid (Prod.snd (Prod.fst v)) X χ S
local notation "Z" => TF.scale (Prod.snd (Prod.fst v))

theorem Capped.pos : 0 < S.card := card_pos.mpr c.live

theorem Capped.step : 0 < X := (Nat.succ_pos r).trans_le c.cheap.1

theorem Capped.machine : 1 < v.1.2 := lt_of_le_of_lt (show 1 ≤ S.card from c.pos) c.large

theorem Capped.bound : (Z)*(X*S.card)*128 ≤ fee := by
  unfold bid tariff
  rw [show (Z)*(X*S.card)*128 = 128*(Z)*(X*S.card) by ring]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem Capped.flat : S.card ≤ (Z)*(X*S.card) :=
  (Nat.le_mul_of_pos_left _ c.step).trans (Nat.le_mul_of_pos_left _ (scale_one _))

theorem Capped.base : S.card+1 ≤ fee := by
  have := c.flat; have := c.bound; have := c.pos; omega

theorem Capped.plus : 0 < fee := (Nat.succ_pos _).trans_le c.base

theorem Capped.sampling :
    Vault.sampling ε ((dark χ S).card+1) (Port.width v.1.1.1) (S.card+1) + 1 ≤ (fee:ℝ) := by
  have h := c.cheap.2.2 _ (S.card+1) (Nat.succ_le_succ c.small)
  refine le_trans (add_le_add_left h 1) ?_
  have x : X*(S.card+1)+1 ≤ fee := by
    have p := Nat.le_mul_of_pos_right X c.pos
    have d := Nat.le_mul_of_pos_left (X*S.card) (scale_one v.1.2)
    have := c.bound; have := c.step
    rw [Nat.mul_add,Nat.mul_one]
    omega
  exact_mod_cast x

theorem Capped.tf : TF.fee ∅ (here S χ) v.1.2 ≤ fee := by
  simp only [TF.fee,TF.mass,Loom.quota,Loom.darkQuota,card_empty,
    show Spine.dark (here S χ) ∅ = ∅ from filter_empty _,Partition.dark_cast,
    Fintype.card_coe,Nat.sub_zero]
  have a := Nat.mul_le_mul (show S.card + 1 ≤ S.card*2 by have := c.pos; omega)
    ((Nat.succ_le_succ c.small).trans c.cheap.1)
  have b := Nat.mul_le_mul_right (Z) a
  have := c.bound
  linarith only [this,b]

theorem Capped.sort (q : s.1 = S.card) :
    Seat.cost (s,values,n) + 1 ≤ fee := by
  change (s.1+2)*(logFactor s.1+1)+1 ≤ _
  rw [q]
  have a := Nat.mul_le_mul (show S.card+2 ≤ 3*S.card by have := c.pos;omega)
    (show logFactor S.card + 1 ≤ 2*(Z) by
      have := scale_log c.large.le; have := scale_one v.1.2;omega)
  have u := Nat.mul_le_mul_left (Z) (Nat.le_mul_of_pos_left S.card c.step)
  have := c.bound
  have := c.flat
  have := c.pos
  linarith only [a,u,c.bound,c.flat,c.pos]

end NR15.Root.Cargo
