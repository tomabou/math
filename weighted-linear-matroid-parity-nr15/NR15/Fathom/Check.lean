import NR15.Fathom.Entry
import NR15.Fathom.Produce
import NR15.Tier.ZdBatch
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


theorem pay_flags (x : ι → QueryData F) (h : Budget S)
    (u : ∀ i, ((x i).1.1.1.1.1.count:ℝ) * Fast.price (x i).1.1 ≤ S i) :
    Paid F x (fun i => runAt (x i)) S := by
  let L := fun i => (x i).1.1.1.1.1.count
  let T := fun i => Fast.price (x i).1.1
  have b : Budget T := fun _ => Fast.price_pos _
  have g : Fixed F (fun z : QueryData F => z.1.1.1.1.1.count) := by wireStep
  exact Paid.tabulate (n:=L) (f:=fun i => testAt (x i)) h b 1
    (by simpa [L,T] using u) (g.paid x h) ((Fixed.bit false).paid x h)
      (pay_test (fun j : Tick L => (x j.1,j.2.val)))

theorem fixed_file : Fixed F (fun x : (ℕ × ℕ) × Replace.Packet F => file x.1.1 x.1.2 x.2) := by
  unfold file emptyPage NR53.Repair.Actual.page
  wireStep

abbrev Ship (F : Type) :=
  ((ℕ × ℕ) × Mouth.Scale) × (Splice.Strip F × Mem Bool) × (Mem ℕ × Bool × Bool)

def setup (n d : ℕ) (p : Mouth.Scale) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (key : Mem ℕ) (all high : Bool) : Ship F :=
  (((n,d),p),((κ,D,p₀),m),(key,all,high))

def ready (x : Ship F) :=
  let κ := x.2.1.1.1
  let d := x.1.1.2
  let n := x.1.1.1
  let vs := Observed.ranges n κ x.2.1.1.2.1 x.2.1.1.2.2
  let y := file n d κ
  (y,vs,prepared n d x.1.2 κ x.2.1.1.2.1 x.2.1.1.2.2 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2)


end NR15.Fathom
