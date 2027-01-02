import NR15.Flag.RTFocus
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000

open Branched.Rescan.Renew



open NR15.Flag.RT


open NR15.Height
variable {φ : Replace.Packet F}
local notation "a₁" => orderTag n κ
local notation "a₂" => orderTag m φ

theorem pasted_pin (g : Back.Inserted e a₁ a₂ d) (z : (φ.2.1.2 k).1 < m)
    (s : k < φ.1) : Old.pin n κ (d+k) = e (Old.pin m φ k) := by
  have r : (κ.2.1.2 (d+k)).1 = (e ⟨_,z⟩).val := g.pin k s ⟨_,z⟩ rfl
  simp [Old.pin,r,z]

theorem pasted_level (g : Back.Inserted e a₁ a₂ d) (x : Fin m) (s : k < φ.1) (t : ℤ) :
    t ∈ NR15.Flag.RT.levels a₁ (e x) (d+k) ↔ t - age a₁ (e x) d ∈ NR15.Flag.RT.levels a₂ x k := by
  have u : age a₁ (e x) (d+k) = age a₁ (e x) d + age a₂ x k := by
    unfold age
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun j p => ?_
    have y := lt_trans (mem_range.mp p) s
    simp only [g.area _ y,lengthAt,g.time _ y]
  simp only [NR15.Flag.RT.levels,mem_Icc,u,lengthAt,beginAt,g.time _ s,g.base _ s]
  omega

def revisedAt (n : ℕ) (D : Data F) : Finset (Fin n) :=
  univ.filter (fun i => D.old n i ≠ D.start n i)

theorem locally_marked (i : Fin m) :
    i ∈ revisedOn D e ↔ e i ∈ revisedAt n D := by simp [revisedOn,revisedAt]

theorem pasted_card (u : Back.Inserted e a₁ a₂ d) (i : Fin m)
    (g : ∀ k < κ.1, (a₁).zone k (e i) → ∃ j < φ.1, k = d+j)
    (A : Finset (Fin n)) (l : e i ∈ A) (t : ℤ) (B : Finset ℕ) :
    (screen κ (revisedAt n D) A (e i) t (B.image (d+·))).card ≤
    (screen φ (revisedOn D e) (univ.filter (fun j => e j ∈ A)) i (t-age a₁ (e i) d) B).card := by
  have w (k) (p : k ∈ screen κ (revisedAt n D) A (e i) t (B.image (d+·))) :
      ∃ j < φ.1, k = d+j := by
    obtain ⟨a,b,c⟩ := mem_filter.mp p
    have q := mem_range.mp (mem_sdiff.mp a).1
    rw [← b] at l
    exact g k q (mem_filter.mp l).2
  apply card_le_card_of_injOn (fun k => k - d)
  · intro k b
    obtain ⟨j,r,rfl⟩ := w k b
    simp only [Nat.add_sub_cancel_left,Finset.mem_coe]
    obtain ⟨a,z,x⟩ := mem_filter.mp b
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr r,
      fun h => (mem_sdiff.mp a).2 (mem_image_of_mem (d+·) h)⟩,?_,
      (pasted_level u i r t).mp x⟩
    rw [← z]
    ext l
    simp only [mem_filter,mem_univ,true_and,locally_marked,u.area _ r]
  intro k a l b y
  obtain ⟨j,r,rfl⟩ := w k a
  obtain ⟨k,s,rfl⟩ := w l b
  exact congrArg (d+·) (by simpa using y)
end NR53.Repair.Actual.Forest.Review

