import NR15.Tier.LrWindow
import NR15.Tier.SfBand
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


def runAt (u : Batch F) := groupStep u.1.1.1.1 u.1.1.1.2 u.1.1.2
  u.1.2.1.1 u.1.2.1.2 u.1.2.2.1 u.1.2.2.2 u.2.1 u.2.2

def hits (u : Batch F) := decide (0 < u.1.1.2.1)
def Room (δ : ℝ) (u : Batch F) (N p : ℕ) (S : ℝ) :=
  Shear.area u.1.2.1.2 u.1.1.2.1 ≤ S ∧
  Shear.shortPrice δ (Compact.count (dirs u)) u.1.2.2.1 u.1.1.2.1 u.1.2.1.1 N 4 p ≤ S ∧
  Certified u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2.1.1 u.1.2.1.2 u.1.2.2.1 u.1.2.2.2 N p u.2.1 u.2.2

theorem pay_active (d : 0 < δ) (a : ι → Batch F) (q : Budget S)
    (v : ∀ i, hits (a i)) (r : ∀ i, Room δ (a i) (N₀ i) (Q₀ i) (S i)) :
    Paid F a (fun i => runAt (a i)) S := by
  have j := pay_frame a q (fun i => (r i).1)
  have w := Compact.pay_output (fun i => (dirs (a i),make (a i))) d N₀ Q₀
    (fun i => (r i).2.2.closed) (fun i => (r i).2.2.fits)
    (T:=S) (fun i => (r i).1) (fun i => (r i).2.1)
  refine (j.seq w).congr ?_
  intro i
  have o := v i
  unfold hits at o
  rw [runAt,groupStep,ite_eq_left o]
  rfl

set_option maxHeartbeats 800000 in
theorem pay_step (d : 0 < δ) (a : ι → Batch F) (q : Budget S)
    (r : ∀ i, hits (a i) → Room δ (a i) (N₀ i) (Q₀ i) (S i)) :
    Paid F a (fun i => runAt (a i)) S := by
  have z : Fixed F (@hits F) := by wireStep
  apply Paid.split q (z.paid a q)
  · let L := {i : ι // hits (a i)}
    exact pay_active (ι:=L) (S:=fun i => S i.val) (N₀:=fun j => N₀ j.val)
      (Q₀:=fun j => Q₀ j.val) d (fun j => a j.val) (fun j => q j.val)
      (fun j => j.property) (fun j => r j.val j.property)
  let L := {i : ι // ¬hits (a i)}
  have u := Paid.input (F:=F) (a:=fun j : L => a j.val) (T:=fun j => S j.val)
  refine u.snd.snd.congr ?_
  intro j
  have o := j.property
  unfold hits at o
  rw [runAt,groupStep,ite_eq_right o]

end NR15.Spur
