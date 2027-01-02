import NR15.Exception.Ready
import NR15.Tier.RaWindow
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


def reading (κ : Replace.Packet F) (P : Fin n → ℤ) (i j : Fin n) (k : ℕ) :=
  localAt (orderTag n κ) P k i + age (orderTag n κ) j k

variable (h : Raw n χ κ D p₀)
include h

theorem same_path (a₀ : k ≤ t) (b₀ : t < κ.1) (e : i ∈ zone k) (f : j ∈ zone k) :
    (Γ).zone t i ↔ (Γ).zone t j :=
  ⟨fun a => h.nested a₀ b₀ e a f,fun a => h.nested a₀ b₀ f a e⟩

theorem same_reading (P : Fin n → ℤ) (a₀ : k ≤ l) (b₀ : l < κ.1)
    (e : i ∈ zone k) (f : j ∈ zone k) (g₀ : ∀ t, k ≤ t → t < l → tip t ≠ i) :
    reading κ P i j k = reading κ P i j l := by
  have c : l ≤ (Γ).count := b₀.le
  have s : ∑ t ∈ Ico k l, amount (Γ) i t =
      ∑ t ∈ Ico k l, if (Γ).zone t j then lengthAt (Γ) t else 0 := by
    apply sum_congr rfl
    intro t t₀
    obtain ⟨a,b⟩ := mem_Ico.mp t₀
    have w : ((Γ).flags t).1 ≠ ((Γ).axes i).val := by
      change point κ t ≠ i.val
      rw [h.axis (b.trans b₀)]
      exact fun r => g₀ t a b (Fin.ext r)
    simp only [NR15.Height.amount,ite_eq_right w,same_path h a (b.trans b₀) e f]
  rw [reading,reading,Height.change a₀ c,s,age,age,←sum_range_add_sum_Ico _ a₀]
  omega

theorem at_level (a₀ : k < κ.1) (w : Window n κ (localAt (Γ) P))
    (e : Old.delta n κ k i ≠ 0) (j : Fin n) : reading κ P i j k ∈ levels (Γ) j k := by
  have m : i ≠ tip k := fun r => e (r.symm ▸ (h.proper a₀).diag)
  have b : (Γ).col k i ≠ 0 := by
    simpa [Old.delta,offset,axis,Ne.symm m] using e
  obtain ⟨_,u,v⟩ := w.hit _ a₀ i b
  rw [reading,NR15.Flag.RT.levels,mem_Icc]
  omega


end NR15.Exception
