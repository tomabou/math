import NR15.Tier.UbOpen
import NR15.Tier.TlCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Page
open NR53 Front Phys Finset NR15.Petal NR15.Small.Screen Vault Classical
variable {F : Type} [Field F] [DecidableEq F] {n a k i j h q : ℕ}
  {x : Vault.Library F} {z : Cabinet F} {ι : Type*} {T : ι → ℝ}
  {A : ι → Vault.Library F}
set_option maxHeartbeats 1000000

abbrev Ask (F : Type) := (Bank F × ℕ) × ℕ
def speed (b : Bank F) := logFactor b.1.2.2

theorem enough (b : Bank F) : 1 ≤ speed b := logFactor_pos _
theorem positive (B : ι → Bank F) : Budget (fun i => (speed (B i):ℝ)) := by
  intro i; dsimp only; exact_mod_cast enough (B i)

def amount (p : Ask F) := segments (column p.1.1 p.1.2)
def high (p : Ask F) (k : ℕ) := Strips.above (list p.1.1 p.1.2) p.2 k

theorem pay_which (y : ι → Ask F) :
    Paid F y (fun i => which (y i).1.1 (y i).1.2 (y i).2)
      (fun i => (speed (y i).1.1:ℝ)) := by
  have m : Fixed F (fun p : Ask F => amount p) := by dsimp only [amount,segments,column]; wireStep
  have h : Fixed F (fun p : Ask F × ℕ => high p.1 p.2) := by wireStep
  have p := Front.Archive.pay_cut (m:=amount) (p:=high) y m h
  have l (i) : logFactor (amount (y i)) ≤ speed (y i).1.1 :=
    logFactor_mono (min_le_right _ _)
  exact (p.mono (fun i => Nat.cast_le.mpr (l i))).seq
    (((Fixed.var (F:=F) (X:=ℕ)).dec (.num 1)).paid _ (positive _))

set_option maxHeartbeats 2000000 in
theorem fixed_fetch :
    Fixed F (fun u : Ask F × ℕ => fetch u.1.1.1 u.1.1.2 u.1.2 u.2) := by
  dsimp only [fetch,frame,Vault.read,Spine.row,Spine.totals,Spine.length,Petal.payment,Petal.used,Petal.signal,Petal.contactTime,column,Vault.ht]
  simp only [scheduled_eq]
  wireStep

theorem make_lookup (y : ι → Ask F) (r : ι → Mem ℕ) :
    Makes F r y (fun i => lookup (y i).1.1 (y i).1.2 (y i).2)
      (fun i => speed (y i).1.1) :=
  (Paid.input.pair (pay_which y)).feed
    (Makes.fixed fixed_fetch _ r (fun _ => enough _))

theorem make_pile (y : ι → Bank F × ℕ) (r : ι → Mem ℕ) :
    Makes F r y (fun i => pile (y i).1 (y i).2) (fun i => speed (y i).1) := by
  have h (i) : 1 ≤ speed (y i).1 := enough _
  have p : Fixed F (fun t : Bank F × ℕ => len (column t.1 t.2)) := by dsimp only [column,Vault.len,Vault.ht]; wireStep
  have q : Fixed F (fun t : Bank F × ℕ => ht (column t.1 t.2)) := by dsimp only [column,Vault.len,Vault.ht]; wireStep
  exact (Makes.fixed p y r h).pair ((Makes.fixed q y r h).pair
    (Makes.array (f:=fun i => lookup (y i).1 (y i).2) h (make_lookup _ _)))

theorem make_full (y : ι → Bank F × ℕ) (r : ι → Mem ℕ) :
    Makes F r y (fun i => full (y i).1 (y i).2) (fun i => speed (y i).1) := by
  have h (i) : 1 ≤ speed (y i).1 := enough _
  have p : Fixed F (fun t : Bank F × ℕ => decide (t.2 < width t.1)) := by wireStep
  have q : Fixed F (fun _ : Bank F × ℕ => blankPile F) := by wireStep
  exact (Makes.branch h (p.paid y (positive _)) (make_pile y r) (Makes.fixed q y r h)).congr
    (by intro i;simp only [full,decide_eq_true_iff])

end NR15.Chamber.Page
