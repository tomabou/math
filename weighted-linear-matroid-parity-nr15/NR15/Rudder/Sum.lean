import NR15.Rudder.Count

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}
local notation "Q₀" => Old.route (id : Fin n → Fin n) file₀ (Middle.silent F n)


structure Sized (n d : ℕ) (p : Mouth.Scale) : Prop where
  width : n ≤ p.1.1
  height : d ≤ p.1.2
  split : p.2.1 = d

theorem add_fee (v : Sized n d p) (i : Fin n) (k : ℕ) :
    n * (if i.val < d then k else 0) + d * k ≤ Mouth.value p i.val * k := by
  rw [Mouth.value,v.split]
  have := v.width
  have := v.height
  split
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [mul_zero,zero_add]
  exact Nat.mul_le_mul_right _ (by omega)

theorem count_bill (κ : Replace.Packet F) (f : ℕ → Prop) (p : Mouth.Scale) :
    ∑ k ∈ chosenSet κ.1 f, Mouth.mass p (Old.area n κ k) =
    ∑ i : Fin n, Mouth.value p i.val * frequency κ f i := by
  have j := double_sum (n:=n) p κ (chosenSet κ.1 f) (fun _ => 1)
  simpa only [mul_one,sum_const, smul_eq_mul,frequency,Volume.weigh] using j

def total (n : ℕ) (p : Mouth.Scale) (κ : Replace.Packet F) (f : ℕ → Prop) :=
  ∑ k ∈ chosenSet κ.1 f, Mouth.mass p (Old.area n κ k)

def usage (n d : ℕ) (v : Log.Pair F) := n*v.2.1 + d*v.1.1

theorem billed (h : Hull.Given n d N H Q κ D p₀ μ m)
    (s : ∀ k < κ.1, sel k = true ↔ f k) (w : Sized n d p) :
    usage n d (pair n d (Fathom.file n d κ) (Observed.ranges n κ D p₀) sel) ≤
      total n p κ f := by
  obtain ⟨u,v⟩ := ledger_size h s
  rw [total,count_bill]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ v) (Nat.mul_le_mul_left _ u))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => add_fee w i _


end NR15.Rudder
