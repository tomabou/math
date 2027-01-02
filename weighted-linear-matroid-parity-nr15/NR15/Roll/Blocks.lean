import NR15.Roll.AcrossPay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell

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
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


open NR15.Root.Carve
variable {q₁ : ℕ} {q₀ : ι → ℕ}


def dropLeft (n q : ℕ) (Y : Grid F) :=
  rectangle n q fun i j => Y i (j+n)
def glue (n q : ℕ) (V W : Grid F) :=
  rectangle n q fun i j => if j < n then V i j else W i (j-n)

def blocks (n N H a b M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ : Mem Bool) : ℕ → ℕ → Grid F → Grid F
  | 0,_,V => V
  | k+1,q,V =>
    glue n q (across n N H a b M (min q n) κ D p₀ b₀ V)
      (blocks n N H a b M κ D p₀ b₀ k (q-n) (dropLeft n q V))

def column (n : ℕ) (Y : Grid F) (j : ℕ) : Fin n → F := fun i => Y i.val j

theorem Permit.blocks_ok (y : Permit n N H a b M κ D p₀ b₀)
    (k : ℕ) (c : q₁ ≤ k*n) (r : q₁ ≤ H*H) (i : Fin n) (j : ℕ) (t : j < q₁) :
    blocks n N H a b M κ D p₀ b₀ k q₁ V₁ i.val j =
      restAt n κ b₀ N H a i ⬝ᵥ column n V₁ j := by
  induction k generalizing q₁ V₁ j with
  | zero => simp at c; omega
  | succ k ih =>
    rw [blocks,glue,rectangle_in _ i.isLt t]
    by_cases u : j < n
    · rw [ite_eq_left u]
      let R : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => V₁ i.val j.val
      have L : Handoff.Table n (min q₁ n) R V₁ := fun _ _ _ _ => rfl
      exact y.across_ok (min_le_right ..) ((min_le_left ..).trans r) L
        i ⟨j,u⟩ i.isLt (lt_min t u)
    rw [ite_eq_right u]
    rw [Nat.succ_mul] at c
    rw [ih (q₁:=q₁-n) (by omega) (by omega) (j-n) (by omega)]
    refine congrArg (restAt n κ b₀ N H a i ⬝ᵥ ·) ?_
    ext l
    rw [column,dropLeft,rectangle_in _ l.isLt (show j-n < q₁ by omega),Nat.sub_add_cancel (by omega)]
    rfl


end NR15.Root.Shell
