import NR15.Rudder.Select
import NR15.Fathom.Ready
import NR15.Tier.ZgPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}

open NR15.Fathom
variable {A : Type} {z : ι → A} {x : ι → Refill.File F}
    {vs : ι → Fast.Ranges} {sel : ι → Mem Bool} {u : ι → Grid F × Grid F}
    {b₀ : ι → ℕ} {q : ι → Log.Pair F} {v : ι → Bool}


theorem paid_sublog (b : Budget S) (y : Paid F z x S) (j : Paid F z vs S)
    (t : Paid F z sel S) (w : Paid F z b₀ S)
    (e : ∀ i, ((x i).count:ℝ) ≤ S i)
    (l : ∀ i, ((vs i).1.1:ℝ)*((b₀ i:ℝ)+1) ≤ S i) :
    Paid F z (fun i => sublog (x i) (vs i) (sel i) (b₀ i)) S := by
  let R := (Refill.File F × Mem Bool) × ℕ
  have a : Fixed F (fun r : R => r.1.1.count) := by wireStep
  have g : Fixed F (fun r : R × ℕ => r.1.1.2 r.2 && decide (Fast.peak r.1.1.1 r.2 < r.1.2)) :=
    by wireStep
  have p := ((y.pair t).pair w).seq (a.payTab (.bit false) g _ b e)
  exact ((y.pair j).pair (p.pair w)).seq (Ruler.compact_paid _ b l)

theorem paid_pair (b : Budget S) (y : Paid F z x S) (j : Paid F z vs S)
    (t : Paid F z sel S) (a : Paid F z n₀ S) (r : Paid F z d₀ S)
    (s : ∀ i, d₀ i ≤ n₀ i) (e : ∀ i, ((x i).count:ℝ) ≤ S i)
    (l : ∀ i, ((vs i).1.1:ℝ)*((n₀ i:ℝ)+1) ≤ S i) :
    Paid F z (fun i => pair (n₀ i) (d₀ i) (x i) (vs i) (sel i)) S :=
  (paid_sublog b y j t a e l).pair (paid_sublog b y j t r e (fun i => le_trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr (s i)) _) (by positivity)) (l i)))


end NR15.Rudder
