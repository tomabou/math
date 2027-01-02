import NR15.Rudder.Direct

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


theorem flat_fee (v : Hull.Permit n d N H Q κ D p₀ m) :
    ((n:ℝ)+1)*(d+1:ℝ) ≤ allowance N H := by
  have c : (n:ℝ)+1 ≤ coin N :=
    (add_le_add_left (Nat.cast_le.mpr v.space.cols) _).trans (base_le _)
  have l : (d:ℝ) ≤ (H:ℝ)*H := by exact_mod_cast v.space.rank
  rw [mul_comm,allowance]
  exact mul_le_mul (add_le_add_left l _) (by linarith only [c,coin_pos N])
    (by positivity) (by positivity)

theorem length_fee (v : Pays n N H κ D) : (κ.1:ℝ) ≤ allowance N H := by
  linarith only [Pays.enough N H,coin_pos N,v.stock,Nat.cast_nonneg (α:=ℝ) n]

theorem Scheduled.fee {B : ℕ} {s : Mouth.Scale} {y : Mem ℕ} {c : Bool}
    (v : Scheduled n d N H Q s κ D p₀ m y c B) :
    let P := built (setup n d s κ D p₀ m y c false)
    Transmit.charge n d P.2.1 P.1.1 1 ≤ allowance N H + B := by
  dsimp only
  have g : (usage n d (built (setup n d s κ D p₀ m y c false)):ℝ) ≤ B :=
    Nat.cast_le.mpr v.used
  rw [usage,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at g
  rw [Transmit.charge,Nat.cast_one]
  linarith only [g,flat_fee v.permit]


end NR15.Rudder
