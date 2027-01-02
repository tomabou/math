import NR15.Root.MdGuideLow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

open NR15.Tier.Track
variable {c₀ : ℕ → Option ℤ} {w : Set (Fin n) → Prop}
local notation "old₀" => orderTag n κ
local notation "new₀" => orderTag n (clip n κ m)

variable {b₀ m₀ : Mem Bool} {M : ℕ} {V₀ : Grid F}
local notation "χ₀" => fun i : Fin n => b₀ i.val
local notation "high" => heavy n κ b₀ (sort N H a)
local notation "low" => fun k => ¬high k
local notation "book" => shelf n κ D p₀ m
local notation "view" => clip n κ m
local notation "guide" => Data.thin (book)
def unmarked (n : ℕ) (κ : Replace.Packet F) (μ : Fin n → Prop) (b : Mem Bool)
    (N H a : ℕ) (k : ℕ) :=
  ¬heavy n κ b (sort N H a) k ∧ ¬Reel.flagged κ μ k

def backed (κ : Replace.Packet F) (b : Mem Bool) (N H a : ℕ) (μ : Fin n → Prop)
    (K : Matrix (Fin n) (Fin n) F) :=
  through κ (unmarked n κ μ b N H a) K κ.1

def attended (n : ℕ) (κ : Replace.Packet F) (μ : Fin n → Prop) (b : Mem Bool)
    (N H a : ℕ) (k : ℕ) :=
  ¬heavy n κ b (sort N H a) k ∧ Reel.flagged κ μ k

local notation "site" => unmarked n κ μ b₀ N H a
local notation "item" => attended n κ μ b₀ N H a

omit [NeZero n] in
theorem layers (n : ℕ) (κ : Replace.Packet F) (μ : Fin n → Prop) (b₀ : Mem Bool)
    (N H a : ℕ) :
    Stacks n κ (unmarked n κ μ b₀ N H a) (attended n κ μ b₀ N H a)
      (fun k => ¬heavy n κ b₀ (sort N H a) k) := by
  refine ⟨fun _ _ => ?_,?_⟩
  · unfold unmarked attended
    tauto
  intro k _ x l _ y h
  obtain ⟨i,r,g⟩ := x.2
  exact y.2 ⟨i,h r,g⟩

theorem low_marked (v : Raw n χ κ D p₀)
    (e : m = mask n N H a κ D b₀) (μ : Fin n → Prop) :
    Shoal.charged (view) μ = chain (Reel.step n κ) (attended n κ μ b₀ N H a) κ.1 := by
  rw [Shoal.charged,Reel.marked]
  simp only [Nat.zero_add]
  change Filtered.chain (Reel.step n (view)) (Reel.flagged (view) μ) (idx m κ.1) = _
  rw [charge_eq le_rfl]
  apply Filtered.same
  intro k h
  rw [attended,e,upper_iff v _ h]

theorem remove (v : Raw n χ κ D p₀) (e : m = mask n N H a κ D b₀) (μ : Fin n → Prop) :
    Repair.transport (drive true (Shoal.charged (view) μ)) (lowTable κ b₀ N H a K) =
    backed κ b₀ N H a μ K := by
  rw [low_marked v e,drive,ite_eq_left rfl,lowTable,(layers n κ μ b₀ N H a).transport v le_rfl,
    v.undo]
  rfl

theorem insert (v : Raw n χ κ D p₀) (e : m = mask n N H a κ D b₀) (μ : Fin n → Prop) :
    Repair.transport (drive false (Shoal.charged (view) μ)) (backed κ b₀ N H a μ K) =
    lowTable κ b₀ N H a K := by
  rw [low_marked v e,drive,ite_eq_right Bool.false_ne_true,lowTable,
    (layers n κ μ b₀ N H a).transport v le_rfl]
  rfl

def sweep (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m : Mem Bool) (e : Bool) (V : Grid F) :=
  let f := mask n N H a κ D b
  let x := (shelf n κ D p₀ f).out
  Match.guided n H b (clip n κ f) x.1 x.2 m e V

structure Order (n N H a M Q : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (μ : Fin n → Prop) (m : Mem Bool) : Prop where
  exact : Exact n N H H M κ D p₀ b
  permit : ∃ _ : NeZero n, let f := mask n N H a κ D b
    let x := (shelf n κ D p₀ f).out
    Match.Calm n N H (4*a+14) Q b (clip n κ f) x.1 x.2 μ m

theorem arrange (e : Maid n N H a M κ D p₀ b₀)
    (f : ∀ i, m₀ (Fin.val i) = true ↔ μ i)
    (u : Invoice n κ μ s) (p : (4*a+14)*s ≤ H*Q) :
    Order n N H a M Q κ D p₀ b₀ μ m₀ :=
  ⟨⟨inferInstance,e.toLayout⟩,inferInstance,calm e f u p rfl⟩

namespace Order
variable (h : Order n N H a M Q κ D p₀ b₀ μ m₀)
include h
local notation "page" => mask n N H a κ D b₀

theorem lifted (x : Match.Lined (χ₀) (lowTable κ b₀ N H a K) V₀) :
    Match.Lined (χ₀) (backed κ b₀ N H a μ K)
      (sweep n N H a κ D p₀ b₀ m₀ true V₀) := by
  obtain ⟨i,b⟩ := h.permit
  obtain ⟨_,z⟩ := h.exact
  have r := Match.Calm.moved (e:=true) b x
  rw [remove z.raw rfl] at r
  exact r

theorem lowered (x : Match.Lined (χ₀) (backed κ b₀ N H a μ K) V₀) :
    Match.Lined (χ₀) (lowTable κ b₀ N H a K)
      (sweep n N H a κ D p₀ b₀ m₀ false V₀) := by
  obtain ⟨i,b⟩ := h.permit
  obtain ⟨_,z⟩ := h.exact
  have r := Match.Calm.moved (e:=false) b x
  rw [insert z.raw rfl] at r
  exact r

omit [NeZero n] in
theorem valid :
    Match.Valid n N H (4*a+14) Q b₀ (clip n κ (page))
      (shelf n κ D p₀ (page)).thin (shelf n κ D p₀ (page)).positions m₀ := by
  obtain ⟨i,b⟩ := h.permit
  exact ⟨i,μ,b⟩
end Order

end NR15.Root.Tidy
