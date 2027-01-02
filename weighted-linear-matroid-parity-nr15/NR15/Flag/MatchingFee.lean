import NR15.Flag.MatchingTicket
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


namespace Matching

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {c : ℕ → Option ℤ} {W : ℕ}
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

open NR15.Cedar NR15.Laurel NR53.Branched.Refill
variable {fees : Mem ℤ} {δ : Bool}


theorem verdict (a : Upper.Kept (A₁).Known δ 0 γ f π p (signs χ) P A₀)
    (d : κ.1 = γ.nodes) (h : k < κ.1) :
    Laurel.Law n (replica n π κ) k :=
  NR15.Root.Labels.laws (x:=replica n π κ) a.taped (by intro i w;omega)
    (fun i _ => by symm; exact dite_eq_left i.isLt) (Nat.zero_le _) (by rwa [zero_add,← d])

def inc (κ : Replace.Packet F) (i : Fin n) (k : ℕ) :=
  if i ∈ Old.area n κ k then if (κ.2.1.2 k).1 = i.val
      then (κ.2.1.2 k).2.2.2.1 else -(κ.2.1.2 k).2.2.2.1 else 0

theorem tally (i : Fin n) (k) :
    (replica n π κ).price n k i = π i + ∑ t ∈ range k, inc κ i t := by
  induction k with
  | zero =>
    simp only [range_zero,sum_empty,add_zero]
    exact dite_eq_left i.isLt
  | succ k ih =>
    rw [Vote.price_succ,ih,sum_range_succ,← add_assoc]
    change (if i ∈ Old.area n κ k then
      if (κ.2.1.2 k).1 = i.val then _ else _ else _) = _
    unfold inc
    split_ifs <;> simp [File.flags,replica,proxy,sub_eq_add_neg]

theorem price (i : Fin n) (h : k < κ.1) :
    (replica n π κ).price n k i = π i + ∑ t ∈ range κ.1, if t < k then inc κ i t else 0 := by
  rw [tally,← sum_filter,show (range κ.1).filter (fun t => t < k) = range k from by
    ext; simp;omega]

namespace Rows
variable (u : Rows n κ η)
include u

theorem fees_match (t : ∀ k < κ.1, lengthAt (A₁) k = lengthAt (A₂) (u.f k))
    (v : ∀ k < κ.1, (κ.2.1.2 k).1 = (Old.pin n κ k).val)
    (w : ∀ o < η.1, (η.2.1.2 o).1 = (Old.pin n η o).val)
    (i : Fin n) (h : k < κ.1) (y : i ∈ Old.area n κ k) :
    (replica n π κ).price n k i = (replica n π η).price n (u.f k) i := by
  rw [price i h,price i (u.forward h)]
  congr 1
  apply u.sums
  intro l b
  have s := u.enter _ b
  have q : (κ.2.1.2 l).2.2.2.1 = (η.2.1.2 (u.f l)).2.2.2.1 := t l b
  by_cases x : i ∈ Old.area n κ l
  · rw [inc,inc,if_congr (earlier s (u.enter _ h) x y) rfl rfl,s.zone,v l b,s.tip,
      w _ s.new,q]
  simp only [inc,← s.zone,ite_eq_right x,ite_self]

theorem synchronized (t : ∀ k < κ.1, lengthAt (A₁) k = lengthAt (A₂) (u.f k))
    (v : ∀ k < κ.1, Laurel.Law n (replica n π κ) k)
    (w : ∀ o < η.1, Laurel.Law n (replica n π η) o) :
    ∀ k < κ.1, beginAt (A₁) k = beginAt (A₂) (u.f k) := by
  intro k h
  have r := u.fees_match (π:=π) t (fun _ b => (v _ b).pin) (fun _ b => (w _ b).pin)
    _ h (v _ h).inside
  change (replica n π κ).price n k (Old.pin n κ k) = _ at r
  refine (v k h).base.symm.trans (r.trans ?_)
  change (replica n π η).price _ _ (Old.pin n κ k) = _
  rw [(u.enter k h).tip]
  exact (w _ (u.forward h)).base

end Rows
end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil
