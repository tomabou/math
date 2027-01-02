import NR15.Exception.Ready

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {Z J : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "Γ" => orderTag n κ

open NR53.Skew NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Hull NR15.Root.Slice NR15.Flag.RT
variable {χ : Fin n → Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {L : Layers} {η : Replace.Packet F} {P : Fin n → ℤ} {v x y : ℕ}
local notation "tip" => Old.pin n κ
local notation "zone" => Old.area n κ
local notation "lo₀" => start L
local notation "hi₀" => stop L
local notation "φ" => compact n κ L p₀
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "loc" => address n L p₀
local notation "Δ" => Old.delta n (compact n κ L p₀)


variable {s₁ : Mem Bool} {w : Mem ℕ} {δ : ℝ}
namespace Valid
variable (r₀ : NR15.Exception.Valid n d N H b Q κ D p₀ s₁ m w)
include r₀
omit [NeZero n]

theorem bounds : 0 < N ∧ 0 < H ∧ n ≤ N ∧ κ.1 ≤ N ∧ D.1 ≤ H*H ∧
    ∀ t < D.1, cut D (t+1) ≤ N := by
  obtain ⟨h,_,r⟩ := r₀
  exact ⟨(NeZero.pos n).trans_le r.width,r.pos.trans_le r.limit,r.width,r.length,r.splits,
    fun _ t => (r.raw.blocks.upper t).trans r.length⟩

theorem ceiling (δ₀ : 0 ≤ δ) : (H*H:ℝ) * coin N ≤ Spur.price δ N H Q := by
  have p := r₀.bounds.1
  have f : H*H*(logFactor N*(N+1)) ≤ Spur.amount N H Q := by
    have g : H*H*(N+1) ≤ 100000*N*(H*H+H*Q) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    rw [Nat.mul_comm (logFactor N),← Nat.mul_assoc,Spur.amount]
    exact Nat.mul_le_mul g ((Nat.le_succ _).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  apply le_trans _ (Spur.grow δ₀ r₀.bounds.2.1 _)
  simpa only [coin,Spur.base,Nat.cast_mul,Nat.cast_add_one] using (Nat.cast_le (α:=ℝ)).mpr f

theorem scale (δ₀ : 0 ≤ δ) : coin N ≤ Spur.price δ N H Q := by
  have h := r₀.bounds.2.1
  have e : 1 ≤ (H*H:ℝ) := by exact_mod_cast (show 1 ≤ H*H from Nat.mul_pos h h)
  exact (le_mul_of_one_le_left (zero_le_one.trans (coin_pos _)) e).trans (r₀.ceiling δ₀)

theorem budget (δ₀ : 0 ≤ δ) : 1 ≤ Spur.price δ N H Q :=
  (coin_pos _).trans (r₀.scale δ₀)

theorem whole (δ₀ : 0 ≤ δ) : Spur.price δ N H Q ≤ Hull.price δ N H Q :=
  le_mul_of_one_le_left (zero_le_one.trans (r₀.budget δ₀)) (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem rows (δ₀ : 0 ≤ δ) : (D.1:ℝ)*coin N ≤ Spur.price δ N H Q :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast r₀.bounds.2.2.2.2.1 : (D.1:ℝ) ≤ H*H)
    (zero_le_one.trans (coin_pos _))).trans (r₀.ceiling δ₀)

theorem tally (δ₀ : 0 ≤ δ) :
    (D.1:ℝ)*((κ.1+1:ℕ):ℝ) ≤ Spur.price δ N H Q ∧
    NR15.Root.Match.Room n D.1 (Spur.price δ N H Q) := by
  have h : (n:ℝ) ≤ coin N := by
    refine le_trans ?_ (base_le N)
    exact (Nat.cast_le.mpr r₀.bounds.2.2.1).trans (le_add_of_nonneg_right zero_le_one)
  have k : ((κ.1+1:ℕ):ℝ) ≤ coin N := by
    refine le_trans ?_ (base_le N)
    rw [Nat.cast_add_one]
    exact add_le_add_left (Nat.cast_le.mpr r₀.bounds.2.2.2.1) _
  exact ⟨(mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)).trans (r₀.rows δ₀),
    h.trans (r₀.scale δ₀),
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (coin_pos _)).trans (r₀.rows δ₀),
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (r₀.rows δ₀)⟩
end Valid


end NR15.Exception
