import NR15.Root.TFReserve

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

theorem unit_mass (χ : I → Bool) (a : 0 < sz) :
    mass ∅ χ ≤ 4*sz*R χ := by
  simp only [mass,darkQuota,dark,Loom.quota,R,filter_empty,card_empty,Nat.sub_zero]
  nlinarith

theorem smaller (s : 0 < d) (w : S.Nonempty) (r : Disjoint S G) :
    charge (here S χ) ∅ (d-1) n ≤ high χ G d n S := by
  have t : 0 < Fintype.card S := by rw [Fintype.card_coe]; exact card_pos.mpr w
  have x := unit_mass (here S χ) t
  rw [Fintype.card_coe] at x
  have e : R (here S χ) ≤ R χ := by
    rw [R,R,Partition.dark_cast]
    exact Nat.succ_le_succ (card_le_card (Partition.dark_le χ (subset_univ S)))
  rw [charge,high,Loom.quota,card_empty,Fintype.card_coe,Nat.sub_zero,
    sdiff_eq_self_of_disjoint r]
  apply Nat.mul_le_mul_right
  have z := Nat.mul_le_mul_left (170000000 * d * S.card) e
  refine le_trans ?_ z
  rw [show d = d-1+1 from (Nat.sub_add_cancel s).symm] at z ⊢
  rw [Nat.add_sub_cancel]
  linarith only [x,Nat.zero_le (S.card * R (here S χ))]

variable {B : Batch F} {Y : Block I F} {l : Section I F}

theorem allowed (a : Admitted K h ρ e χ p u.2.1 l Y B) (v : permitted G χ d l.axes B)
    (r : d ≤ n + 2) :
    Seat.volume (u,B)+1 ≤ seats n l.axes.card := by
  have b := a.type.count
  have c := card_le_card (show l.axes \ G ⊆ l.axes from sdiff_subset)
  have w := card_le_card (show dark χ (l.axes \ G) ⊆ l.axes from
    (filter_subset ..).trans sdiff_subset)
  have t := v.1.trans (Nat.mul_le_mul c (Nat.mul_le_mul_left 2 r))
  have y := v.2.trans (Nat.mul_le_mul w (Nat.mul_le_mul_left 2 r))
  unfold seats Seat.volume
  dsimp only
  rw [a.len]
  nlinarith

theorem price_direct (a : 0 < S.card) (b : logFactor S.card ≤ n)
    (m : w.1.1 = S.card) :
    Seat.cost (directArg x w u.2.1).1 + 1 ≤ seats n S.card := by
  dsimp only [directArg,Seat.cost]
  rw [m,seats]
  nlinarith

end NR15.Root.TF
