import NR15.Fathom.Mass
import NR15.Tier.ArSpeed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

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


abbrev SearchData (F : Type) := ((ℕ × Mouth.Scale) × Replace.Packet F) × Postorder.Split.Table
abbrev SearchAt (F : Type) := SearchData F × ℕ
abbrev Spot (F : Type) := SearchAt F × ℕ

theorem pay_query (x : ι → Spot F) (b : Budget S)
    (z : ∀ i, ((x i).1.1.1.1.1:ℝ) ≤ S i) :
    Paid F x (fun i => query (x i).1.1.1.1.1 (x i).1.1.1.1.2 (x i).1.1.1.2
        (x i).1.1.2 (x i).1.2 (x i).2) S := by
  have t := Fixed.var (F:=F) (X:=Spot F)
  let step := fun r : (Spot F × ℕ) × ℕ => r.2 + stake r.1.1.1.1.1.1.2
    r.1.1.1.1.1.2 r.1.1.2 r.1.2
  have q : Fixed F step := by
    unfold step stake Mouth.value
    simp only [two_mul]
    wireStep
  have u : Fixed F (fun r : Spot F × ℕ =>
      decide (cut r.1.1.1.2 (r.1.1.2+1) ≤ r.1.2) ||
        (decide (cut r.1.1.1.2 r.1.1.2 ≤ r.1.2) && decide (r.1.1.1.1.1.2.2.2 < r.2))) := by
    wireStep
  have v := t.fst.fst.fst.fst.fst.payScan (Fixed.num 0) q x b z
  exact (Paid.input.pair v).thenFixed u b

theorem pay_border (x : ι → SearchAt F)
    (v : ∀ i, (x i).1.1.1.1 ≤ N₀ i) (r : ∀ i, (x i).1.1.2.1 ≤ N₀ i) :
    Paid F x (fun i => border (x i).1.1.1.1 (x i).1.1.1.2 (x i).1.1.2 (x i).1.2 (x i).2)
      (fun i => coin (N₀ i)) := by
  let T := fun i => base (N₀ i)
  have b : Budget T := fun i => one_base _
  have p : Fixed F (fun x : SearchAt F => x.1.1.2.1) := by wireStep
  have g := pay_query (fun i : ι × ℕ => (x i.1,i.2)) (S:=fun i => T i.1)
    (fun i => b i.1) (fun i => base_nat (v i.1))
  exact (Bisect.paid b p g).mono fun i =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (logFactor_mono (r i)))
      (zero_le_one.trans (one_base _))


end NR15.Fathom
