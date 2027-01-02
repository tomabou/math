import NR15.Root.MdCutChain
import NR15.Root.MdInheritance
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carve
open NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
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

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
variable {I : Type} {L : I → Set (Fin n)} {X : Set (Fin n)} {g : I}
   {χ : Fin n → Bool} {pick : ℕ → Prop} {b₀ : Mem Bool}
   {C P₀ X₀ : Matrix (Fin n) (Fin n) F}
   {E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
   {c₀ d₀ : Upper (Fin n)} {ρ : Fin n → Fin n}
   {M M₀ : Form F (Fin n → F)}
local notation "zone" => Old.area n κ
local notation "point₀" => Old.pin n κ
local notation "full₀" => chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)

open NR53.Repair.Actual.Retie NR53.Wedge.Spin.Deferred.Ledger
variable [Fintype I] [DecidableEq I]
   {B₀ : Base I n} {Ξ : I → Act F n}
   {trees : I → Upper (Fin n)} {start₀ : I → ℕ} {time : I → ℤ} {cards : I → Ticket F n}
   {o : ℕ} {sel : Finset I} {θ : Fin n → Fin n} {π₁ : Fin n → ℤ}
   {K₀ : Replace.Packet F}

open NR15.Root.Tidy NR53.Wedge.Spin.Deferred.Nested.Cut Cut.Lens
variable {warm cold : Mem Bool}
    {M₁ : ℕ} {D₁ : Postorder.Split.Table} {p₁ : Mem ℕ}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
local notation "little" => fun k => ¬ heavy n κ b₀ (sort N H a) k
local notation "cold₀" => clip n κ cold
local notation "warm₀" => clip n κ warm
local notation "χ₀" => fun i : Fin n => b₀ (Fin.val i)

open NR53.Branched.Reduce.Peel NR15.Root.Weave

theorem copied_pin (x : k < idx m κ.1) :
    Old.pin n (clip n κ m) k = Old.pin n κ (Tidy.pos m κ.1 k) := by
  simp [Old.pin,Tidy.flag x]

theorem copied_short (s : Coat.Short χ κ) (m : Mem Bool) : Coat.Short χ (clip n κ m) := by
  intro k h l u d c
  rw [Tidy.zone h,Tidy.zone u] at d
  rw [copied_pin h,copied_pin u] at c
  obtain ⟨r,_,v⟩ := Tidy.listed m (show k < idx m κ.1 from h)
  obtain ⟨q,_,w⟩ := Tidy.listed m (show l < idx m κ.1 from u)
  exact v.symm.trans ((congrArg (idx m) (s _ r _ q d c)).trans w)

theorem copied_pad (s : Padded n κ) (m : Mem Bool) : Padded n (clip n κ m) := by
  intro k h i q
  have v := (Tidy.listed m (show k < idx m κ.1 from h)).1
  change ((clip n κ m).2.1.2 k).2.2.2.2 i = false
  rw [Tidy.flag h]
  exact s _ v _ q

theorem copied_depth (v : Depth n κ (Weave.marked N H b χ κ) t) (m : Mem Bool) :
    Depth n (clip n κ m) (Weave.marked N H b χ (clip n κ m)) t := by
  intro i
  apply le_trans _ (v i)
  apply card_le_card_of_injOn (Tidy.pos m κ.1)
  · intro k u
    obtain ⟨e,q,w⟩ := mem_filter.mp u
    have h : k < idx m κ.1 := mem_range.mp e
    rw [Weave.marked,Tidy.zone h,copied_pin h] at q
    rw [Tidy.zone h] at w
    exact mem_filter.mpr ⟨mem_range.mpr (Tidy.listed m h).1,q,w⟩
  intro k u l a e
  have r : k < idx m κ.1 := mem_range.mp (mem_filter.mp u).1
  have p : l < idx m κ.1 := mem_range.mp (mem_filter.mp a).1
  exact (Tidy.listed m r).2.2.symm.trans ((congrArg (idx m) e).trans (Tidy.listed m p).2.2)

theorem copied_count (v : κ.1 ≤ N) (m : Mem Bool) :
    (clip n κ m).1 ≤ N :=
  (rank_le m _).trans v


end NR15.Root.Carve
