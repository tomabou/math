import NR15.Tier.XeTime
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)}

def Occupied (u : Route F n Y) (m : ℕ) (v : Route F n Y') (m' : ℕ) (i : Fin n) :=
  u.tall m i ≤ v.tall m' i ∧ ∀ t, Employed u m i t → Employed v m' i t

theorem Occupied.mono (a : Occupied u m u' m₁ i) :
    minutes u m i ≤ minutes u' m₁ i := by
  rw [minutes,minutes,← sum_range_add_sum_Ico _ (Int.toNat_le_toNat a.1)]
  apply le_add_of_le_of_nonneg
  · apply sum_le_sum
    intro t _
    have := a.2 t
    split_ifs <;> first | omega | tauto
  apply sum_nonneg
  intro t h
  split <;> omega

theorem Occupied.fresh (a : Occupied u m u' m₁ i) (b : minutes u m i = minutes u' m₁ i)
    (e : k < m₁) (r : Age u' i k h) (d : u.tall m i ≤ h) :
    u'.top k ≠ i := by
  intro l
  rw [minutes,minutes,← sum_range_add_sum_Ico _ (Int.toNat_le_toNat a.1)] at b
  have y : ∑ t ∈ range (u.tall m i).toNat, (if Employed u m i t then (1:ℤ) else 0) ≤
      ∑ t ∈ range (u.tall m i).toNat, (if Employed u' m₁ i t then (1:ℤ) else 0) := by
    apply sum_le_sum
    intro t _
    have := a.2 t
    split_ifs <;> first | omega | tauto
  have z : 0 < ∑ t ∈ Ico (u.tall m i).toNat (u'.tall m₁ i).toNat,
      (if Employed u' m₁ i t then (1:ℤ) else 0) := by
    refine sum_pos' (by intros;split <;> omega) ⟨h.toNat,mem_Ico.mpr ?_,?_⟩
    · have := r.end_height e
      have := r.nonneg
      omega
    rw [ite_eq_left (show Employed u' m₁ i h.toNat from
      ⟨k,e,by rwa [Int.toNat_of_nonneg r.nonneg],l⟩)]
    omega
  omega

theorem frozen_minutes (a : ∀ i ∈ T₀, Occupied u m u' m₁ i)
    (b : ∑ i ∈ T₀, minutes u m i = ∑ i ∈ T₀, minutes u' m₁ i) (e : i ∈ T₀) :
    minutes u m i = minutes u' m₁ i := by
  by_contra p
  exact (sum_lt_sum (fun i h => (a i h).mono) ⟨i,e,lt_of_le_of_ne (a i e).mono p⟩).ne b

end NR15.Radius
