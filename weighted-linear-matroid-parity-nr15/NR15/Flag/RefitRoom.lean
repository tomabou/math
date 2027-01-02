import NR15.Flag.RefitPlot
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

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

def setup (N H : ℕ) := ((H*H+1:ℕ):ℝ) * Merge.price (2*N)

structure Room (n N H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (m : Mem Bool) : Prop where
  tall : D.1 ≤ H*H
  count : (enumerate m n).1 ≤ H*H
  cols : n ≤ N
  rows : κ.1 ≤ N

theorem setup_one (N H : ℕ) : 1 ≤ setup N H :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.succ_pos _)) (Merge.floor _)

namespace Room
variable (x : Room n N H κ D m)
include x

theorem rate : Glass.rate ((n,κ),D,p₀) ≤ setup N H := by
  have z : n + κ.1 ≤ 2*N := by rw [two_mul];exact Nat.add_le_add x.cols x.rows
  exact mul_le_mul (by simpa only [Nat.cast_add_one] using
    (Nat.cast_le.mpr (Nat.add_le_add_right x.tall 1) : ((D.1+1:ℕ):ℝ) ≤ _))
    (Glass.price_mono z) (zero_le_one.trans (Merge.floor _)) (by positivity)

theorem bound (h : k ≤ H*H) : (κ.1:ℝ) * ((k+1:ℕ):ℝ) ≤ setup N H := by
  rw [mul_comm]
  have v : κ.1 ≤ 2*N := x.rows.trans (by omega)
  exact mul_le_mul (Nat.cast_le.mpr (Nat.add_le_add_right h 1))
    ((Nat.cast_le.mpr v).trans (Merge.base _)) (by positivity) (by positivity)

theorem width : (n:ℝ) ≤ setup N H :=
  ((Nat.cast_le.mpr (x.cols.trans (show N ≤ 2*N by omega))).trans (Merge.base _)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (Merge.floor _)) (Nat.one_le_cast.mpr (Nat.succ_pos _)))

end Room

theorem paid_tags (a : ∀ i, Room (n₀ i) (N₀ i) (H₀ i) (a₀ i) (D₀ i) (m₀ i))
    (p₁ q₀ : ι → Mem ℕ) :
    Paid F (fun i => (((n₀ i,a₀ i),D₀ i,p₁ i),q₀ i,m₀ i))
      (fun i => tags (n₀ i) (a₀ i) (D₀ i) (p₁ i) (q₀ i) (m₀ i))
      (fun i => setup (N₀ i) (H₀ i)) := by
  let B := fun i => setup (N₀ i) (H₀ i)
  let X := Signs F × Mem ℕ × Mem Bool
  let Y := fun i => (((n₀ i,a₀ i),D₀ i,p₁ i),q₀ i,m₀ i)
  have s : Budget B := fun _ => setup_one .. 
  have x := Paid.input (F:=F) (a:=Y) (T:=B)
  have b := x.fst.fst.snd
  have g := x.fst.seq ((paid_charts _).mono (fun i => (a i).rate))
  have t := (b.pair (g.pair x.snd.fst)).seq (paid_top _ s (fun i => (a i).bound (a i).tall))
  have e := Fixed.enumerate
    (show Fixed F (fun x : X => x.1.1.1) by circuit)
    (show Fixed F (fun x : X × ℕ => x.1.2.2 x.2) by circuit) Y s (fun i => (a i).width)
  exact (b.pair (t.pair e)).seq (Thin.paid_screen _ s (fun i => (a i).bound (a i).count))

end NR15.Flag.Refit
