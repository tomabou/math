import NR15.Tier.TzCamp
import NR15.Tier.SrLinkBill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Front Phys Classical Finset
open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {F : Type} [Field F] [DecidableEq F] {n a b : ℕ}
  {ι : Type*} {time : ι → ℝ} {n₀ a₀ b₀ : ι → ℕ}
  {x₀ : ι → Sparse.Input F} {v₀ : ι → Camp F} {u₀ : ι → Sparse.Stage F}
  {s₁ : ι → ℕ → Camp F} {t₁ : ι → ℕ → ℕ}
set_option maxHeartbeats 1200000

def fare (n a b : ℕ) := levy n a b + ((b:ℝ)+1)*Desk.bill n

theorem levy_fare (n a b : ℕ) : levy n a b ≤ fare n a b :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans (Desk.bill_pos _)))

theorem area_fare (n a b : ℕ) : areaCost n a ≤ fare n a b :=
  (levy_le ..).trans (levy_fare ..)

theorem expense_fare (x : Canvas F) (d : Header) (u : x.1 = (n,a))
    (e : x.trials.1 ≤ 2*(4*a+2)) (b : ℕ) (lib : Vault.Library F)
    (w : Vault.extent lib = n) (r : March.Hint) :
    March.expense (Vault.pack lib (x.start d),r) b ≤ fare n a b := by
  change ((b:ℝ)+1)*(Dual.fee (x.start d)+Desk.bill (Vault.extent lib)) ≤ _
  rw [w,mul_add]
  exact add_le_add (Forecast.charge x d u e b) le_rfl

abbrev Brief (F : Type) := Canvas F × Packet F × Vault.Library F

def wipe (c : Canvas F) : Canvas F := (c.1,(c.heads,c.prices,blank F),c.2.2)
def encode (x : Camp F) : Brief F := (wipe x.1.1,x.1.2.1,x.2)
def posted (b : Vault.Box F) : Dual.View F :=
  ((((b.1.1,blank F),b.2.1.1),b.2.2),b.2.1.2,blank F)

theorem paid_exit (lib : ι → Vault.Library F) (v : ι → Dual.View F)
    (w : Budget time) (g : ∀ i, (cols (v i).1.1.1:ℝ) ≤ time i) :
    Paid F (fun i => Vault.pack (lib i) (v i))
      (fun i => encode ((resume (v i),(v i).1.1.1),lib i)) time := by
  let x := fun i => Vault.pack (lib i) (v i)
  have f : Fixed F (fun b : Vault.Box F => posted b) := by circuit
  have u := Paid.input (F:=F) (a:=x) (T:=time)
  have p := (f.paid x w).seq (paid_resume (fun i => posted (x i)) w g)
  exact p.pair u.fst

end NR15.Small.Screen.Dual.Forecast.Sprint
