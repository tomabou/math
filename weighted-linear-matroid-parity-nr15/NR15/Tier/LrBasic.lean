import NR15.Tier.LrCount
import NR15.Tier.RfBlocks
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


theorem pay_heads (a : ι → Replace.Packet F × Census)
    (q : Budget S) (p : Budget U) (z : ∀ i, ((a i).1.1:ℝ) * U i ≤ S i)
    (v : ∀ i, ((a i).1.1:ℝ) ≤ U i) :
    Paid F a (fun i => heads (a i).1 (a i).2) S := by
  let P := Replace.Packet F × Census
  let L := fun i => (a i).1.1
  let c := fun i k => last k (contender (a i).1 (a i).2 k) (a i).1.1
  refine Paid.tabulate (n:=L) (f:=c) q p 1 (by simpa [L] using z)
    Paid.input.fst.fst (Fixed.paid (.num 0) a q) ?_
  have y := Fixed.var (F:=F) (X:=P × ℕ)
  have g : Fixed F (fun x : ((P × ℕ) × ℕ) × ℕ =>
      if contender x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 then x.1.2 else x.2) := by wireStep
  exact y.fst.fst.fst.payScan y.snd g (fun j : Tick L => (a j.1,j.2.val))
    (fun j => p j.1) (fun j => v j.1)

theorem pay_times (a : ι → Replace.Packet F × Schedule)
    (q : Budget S) (p : Budget U) (z : ∀ i, ((a i).1.1:ℝ) * U i ≤ S i)
    (v : ∀ i, ((a i).1.1:ℝ) ≤ U i) :
    Paid F a (fun i => times (a i).1 (a i).2) S := by
  let P := Replace.Packet F × Schedule
  let L := fun i => (a i).1.1
  let c := fun i k => timeAt (a i).1 (a i).2 ((a i).2.1 k).2 ((a i).2.2 k) k
  refine Paid.tabulate (n:=L) (f:=c) q p 1 (by simpa [L] using z)
    Paid.input.fst.fst (Fixed.paid (.int 0) a q) ?_
  have y := Fixed.var (F:=F) (X:=P × ℕ)
  have g : Fixed F (fun x : ((P × ℕ) × ℕ) × ℤ =>
      if matchesAt x.1.1.1.2 (x.1.1.1.2.1 x.1.1.2).2 (x.1.1.1.2.2 x.1.1.2) x.1.2
      then x.2 + (x.1.1.1.1.2.1.2 x.1.2).2.2.2.1 else x.2) := by wireStep
  exact y.snd.payScan (.int 0) g (fun j : Tick L => (a j.1,j.2.val))
    (fun j => p j.1) (fun j => (Nat.cast_le.mpr j.2.isLt.le).trans (v j.1))

theorem pay_plan (a : ι → (ℕ × Replace.Packet F) × Mem Bool)
    (q : Budget S) (p : Budget U)
    (z : ∀ i, ((a i).1.2.1:ℝ) * U i ≤ S i) (v : ∀ i, ((a i).1.2.1:ℝ) ≤ U i)
    (w₀ : ∀ i, ((a i).1.1:ℝ) ≤ U i) (l₀ : ∀ i, (logFactor (a i).1.1:ℝ) ≤ U i) :
    Paid F a (fun i => plan (a i).1.1 (a i).1.2 (a i).2) S := by
  let L := fun i => (a i).1.2.1
  let c := fun i k => (mentioned (a i).1.1 (a i).1.2 (a i).2 k,level (a i).1.1 (a i).1.2 k)
  have y := Paid.input (F:=F) (a:=a) (T:=S)
  have h := Paid.tabulate (n:=L) (f:=c) q p 1 (by simpa [L] using z) y.fst.snd.fst
    ((Fixed.bit false).pair (Fixed.num 0) |>.paid a q) (pay_cell
      (fun j : Tick L => (a j.1,j.2.val)) (fun j => p j.1) (fun j => w₀ j.1) (fun j => l₀ j.1))
  exact h.pair ((y.fst.snd.pair h).seq (pay_heads _ q p z v))

end NR15.Spur

