import NR15.Tier.ArPlan
import NR15.Tier.LrCount
import NR15.Tier.LrArithmetic
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}


def Permit (n d N H Q : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (m : Mem Bool) : Prop :=
  ∃ (_ : NeZero n) (μ : Fin n → Prop), Given n d N H Q κ D p μ m

def coin (N : ℕ) := (logFactor N:ℝ) * base N
def price (δ : ℝ) (N H Q : ℕ) := ((logFactor N+1:ℕ):ℝ) * Spur.price δ N H Q

theorem coin_pos (N : ℕ) : 1 ≤ coin N :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (logFactor_pos _)) (one_base _)

theorem base_le (N : ℕ) : base N ≤ coin N :=
  le_mul_of_one_le_left (zero_le_one.trans (one_base N)) (Nat.one_le_cast.mpr (logFactor_pos _))

namespace Permit
variable (r : Permit n d N H Q κ D p₀ m)
include r

theorem space : Space n d N H κ D := by
  obtain ⟨_,_,v⟩ := r
  exact v.toSpace

theorem pos : 0 < N := by
  obtain ⟨i,_,v⟩ := r
  exact (NeZero.pos n).trans_le v.cols

theorem ceiling (δ₀ : 0 ≤ δ) :
    (H*H:ℝ) * coin N ≤ Spur.price δ N H Q := by
  have p := r.pos
  have f : H*H*(logFactor N*(N+1)) ≤ amount N H Q := by
    have g : H*H*(N+1) ≤ 100000*N*(H*H+H*Q) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    rw [Nat.mul_comm (logFactor N),← Nat.mul_assoc,amount]
    exact Nat.mul_le_mul g ((Nat.le_succ _).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  apply le_trans _ (grow δ₀ r.space.positive _)
  simpa only [coin,base,Nat.cast_mul,Nat.cast_add_one] using (Nat.cast_le (α:=ℝ)).mpr f

theorem cost (δ₀ : 0 ≤ δ) : coin N ≤ Spur.price δ N H Q := by
  have e : 1 ≤ (H*H:ℝ) := by exact_mod_cast (show 1 ≤ H*H from Nat.mul_pos r.space.positive r.space.positive)
  exact (le_mul_of_one_le_left (zero_le_one.trans (coin_pos _)) e).trans (r.ceiling δ₀)

theorem budget (δ₀ : 0 ≤ δ) : 1 ≤ Spur.price δ N H Q :=
  (coin_pos _).trans (r.cost δ₀)

theorem whole (δ₀ : 0 ≤ δ) : Spur.price δ N H Q ≤ price δ N H Q :=
  le_mul_of_one_le_left (zero_le_one.trans (r.budget δ₀)) (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem rows (δ₀ : 0 ≤ δ) : (D.1:ℝ)*coin N ≤ Spur.price δ N H Q :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast r.space.tall : (D.1:ℝ) ≤ H*H)
    (zero_le_one.trans (coin_pos _))).trans (r.ceiling δ₀)

theorem outer (δ₀ : 0 ≤ δ) :
    ((logFactor n+1:ℕ):ℝ)*Spur.price δ N H Q ≤ price δ N H Q :=
  mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.add_le_add_right (logFactor_mono r.space.cols) _))
    (zero_le_one.trans (r.budget δ₀))

end Permit

abbrev Search (F : Type) := (((ℕ × Replace.Packet F) × Mem Bool) × Postorder.Split.Table) × ℕ × ℕ

theorem pay_boundary (a : ι → Search F)
    (v : ∀ i, (a i).1.1.1.1 ≤ N₀ i) (r : ∀ i, (a i).1.1.1.2.1 ≤ N₀ i) :
    Paid F a (fun i => boundary (a i).1.1.1.1 (a i).1.1.1.2 (a i).1.2 (a i).1.1.2 (a i).2.1 (a i).2.2)
      (fun i => coin (N₀ i)) := by
  let T := fun i => base (N₀ i)
  let w := fun i => ask (a i).1.1.1.1 (a i).1.1.1.2 (a i).1.2 (a i).1.1.2 (a i).2.1 (a i).2.2
  have b : Budget T := fun i => one_base _
  have p : Fixed F (fun x : Search F => x.1.1.1.2.1) := by wireStep
  have e : Paid F (fun i : ι × ℕ => (a i.1,i.2)) (fun i => w i.1 i.2) (fun i => T i.1) := by
    let X := fun i : ι × ℕ => (a i.1,i.2)
    have y : Budget (fun i : ι × ℕ => T i.1) := fun i => b i.1
    have z := Paid.input (F:=F) (a:=X) (T:=fun i => T i.1)
    have l := (z.fst.fst.fst.pair z.snd).seq
      (pay_cell _ y (fun i => base_nat (v i.1)) (fun i => base_log (v i.1)))
    have k : Fixed F (fun u : (Search F × ℕ) × Bool × ℕ =>
      let d := u.1.1.1.2
      let t := u.1.1.2.2
      decide (cut d (t+1) ≤ u.1.2) ||
       (decide (cut d t ≤ u.1.2) && u.2.1 && decide (u.1.1.2.1 ≤ u.2.2))) := by wireStep
    exact (z.pair l).thenFixed k y
  exact (Bisect.paid b p e).mono fun i =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (logFactor_mono (r i)))
      (zero_le_one.trans (one_base _))

end NR15.Hull

