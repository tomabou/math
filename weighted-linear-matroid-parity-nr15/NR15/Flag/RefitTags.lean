import NR15.Flag.Refit
import NR15.Flag.GlassChartPay
import NR15.Root.MdThinPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

def tallyStep (v : Fast.Ranges) (i k t x : ℕ) :=
  x + (min k (Postorder.Split.cut v.1 (t+1)) - v.2.1 t i)

def tally (v : Fast.Ranges) (i k : ℕ) := scan 0 (tallyStep v i k) v.1.1

def top (κ : Replace.Packet F) (v : Fast.Ranges) (q : Mem ℕ) :=
  tab false κ.1 fun k =>
    let i := (κ.2.1.2 k).1
    decide (q i ≤ tally v i k)

def tags (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (q : Mem ℕ) (m : Mem Bool) :=
  Thin.screen κ (top κ (ranges n κ D p₀) q) (enumerate m n)

variable [NeZero n]
local notation "pt" => Postorder.Split.cut

theorem depth_cut (a : Slice.Raw n χ κ D p₀) (g : i < n) (h : t < D.1)
    (u : pt D t ≤ l) (e : l ≤ pt D (t+1)) :
    Glass.depth κ i l = Glass.depth κ i (pt D t) + (l - entrance κ D t i) := by
  induction l,u using Nat.le_induction with
  | base => rw [Nat.sub_eq_zero_of_le (Charts.limit a h i).1,Nat.add_zero]
  | succ l u ih =>
    rw [Glass.depth_succ,ih (Nat.le_of_succ_le e)]
    split
    · rename_i y
      have := (Charts.inside a h u e g).mp y
      omega
    rename_i y
    have := mt (Charts.inside a h u e g).mpr y
    omega

theorem tally_ok (a : Slice.Raw n χ κ D p₀) (g : i < n) (e : k ≤ κ.1) :
    tally (ranges n κ D p₀) i k = Glass.depth κ i k := by
  suffices h : ∀ t, t ≤ D.1 → scan 0 (tallyStep (ranges n κ D p₀) i k) t =
      Glass.depth κ i (min k (pt D t)) by
    have y := h _ le_rfl
    rw [a.blocks.last,min_eq_left e] at y
    exact y
  intro t b
  induction t with
  | zero => simp [a.blocks.zero,Glass.depth,scan]
  | succ t ih =>
    rw [scan,ih (Nat.le_of_succ_le b)]
    change Glass.depth κ i (min k (pt D t)) +
      (min k (pt D (t+1)) - (ranges n κ D p₀).2.1 t i) = _
    simp only [ranges,tab_in _ _ (show t < D.1 from b),tab_in _ _ g]
    have h := a.blocks.step t b
    rcases le_total (pt D t) k with u|u
    · rw [min_eq_right u,depth_cut a g b (le_min u h.le) (min_le_right ..)]
    have y := u.trans (Charts.limit a b i).1
    rw [min_eq_left u,min_eq_left (u.trans h.le),Nat.sub_eq_zero_of_le y,Nat.add_zero]

theorem chosen (a : Slice.Raw n χ κ D p₀) (s : ∀ i : Fin n, q i.val = d i)
    (r : ∀ i : Fin n, m i.val = true ↔ μ i) :
    Slice.Picked κ.1 D (Near κ d μ) (tags n κ D p₀ q m) := by
  refine a.picked (between a) ?_
  intro k b
  rw [tags,Thin.screen,tab_in _ _ b,Bool.and_eq_true,Thin.heldBy_iff r,
    top,tab_in _ _ b,decide_eq_true_eq,(a.proper b).addr,s,
    tally_ok a (Fin.isLt _) b.le,and_comm]
  rfl

end NR15.Flag.Refit
