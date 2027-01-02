import NR15.Flag.RTPaste
import NR15.Exception.Target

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


variable {Z : Finset (Fin n)} {cell : Fin n → Fin n}

def AtMost (κ : Replace.Packet F) (Z : Finset (Fin n)) (cell : Fin n → Fin n)
    (x : Fin n) : Prop :=
  ∃ B : Finset ℕ, B.card ≤ 52 * (Z.filter (fun i => cell i = cell x)).card ^ 2 ∧
    (∀ k ∈ B, cell (Old.pin n κ k) = cell x) ∧
    ∀ A, x ∈ A → ∀ t, (screen κ Z A x t B).card ≤ 4

theorem atMost_free (h : ¬ ∃ k < κ.1, (orderTag n κ).zone k x) :
    AtMost κ Z cell x := by
  refine ⟨∅,by simp,by simp,?_⟩
  intro A a t
  have z : screen κ Z A x t ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k b
    obtain ⟨r,y,_⟩ := mem_filter.mp b
    rw [← y] at a
    exact h ⟨k,mem_range.mp (mem_sdiff.mp r).1,(mem_filter.mp a).2⟩
  simp [z]

theorem crowded_of_each (h : ∀ x ∈ Z, AtMost κ Z cell x) :
    NR15.Exception.Crowded κ Z cell 2000 := by
  unfold AtMost at h
  choose! B p q r using h
  refine ⟨Z.biUnion B,?_,?_⟩
  · intro i
    let C := Z.filter fun j => cell j = i
    have u : (Z.biUnion B).filter (fun j => cell (Old.pin n κ j) = i) ⊆ C.biUnion B := by
      intro k a
      obtain ⟨z,u⟩ := mem_filter.mp a
      obtain ⟨j,y,l⟩ := mem_biUnion.mp z
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨y,(q j y k l).symm.trans u⟩,l⟩
    calc
      _ ≤ (C.biUnion B).card := card_le_card u
      _ ≤ ∑ x ∈ C, (B x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ C, 52 * C.card ^ 2 := by
        apply sum_le_sum
        intro x a
        obtain ⟨z,w⟩ := mem_filter.mp a
        have s := p x z
        rw [w] at s
        exact s
      _ = C.card * (52 * C.card ^ 2) := by rw [sum_const,smul_eq_mul]
      _ = 52 * C.card ^ 3 := by ring
      _ ≤ 2000 * C.card ^ 3 := by gcongr <;> decide
  intro i a A _ l t
  refine le_trans ?_ (r i a A l t)
  apply card_le_card
  intro k c
  obtain ⟨u,y⟩ := mem_filter.mp c
  obtain ⟨z,v⟩ := mem_sdiff.mp u
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨z,fun b => v (mem_biUnion.mpr ⟨i,a,b⟩)⟩,y⟩
end NR53.Repair.Actual.Forest.Review

