import NR15.Roll.Bottom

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

variable {C : Fin n → Finset ℕ}
local notation "stub" => lowPacket n N H a κ D p₀ b₀
local notation "shelf₁" => blocks n N H a b M κ D p₀ b₀ 64 q₁ V₁
local notation "allOps" => Filtered.chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)


def extra (N H M : ℕ) := 8 * N * H * H * M

omit [NeZero n] in
theorem bound_extra (s : 2*(n+H*H) ≤ N) (v : 4*a+14 ≤ H)
    (p : 0 < M) (u : M ≤ H) (r : q₁ ≤ H*H) (t : k ≤ H*H) :
    k*(n+q₁+1)+n*(4*a+24)*(M*M+1+1) ≤ extra N H M := by
  have hp : 1 ≤ H*H := Nat.mul_pos (by omega) (by omega)
  have z : M ≤ H*M := Nat.le_mul_of_pos_left _ (by omega)
  have j : M*M ≤ H*M := Nat.mul_le_mul_right _ u
  calc
    _ ≤ H*H*N + N*(2*H)*(3*(H*M)) :=
      Nat.add_le_add (Nat.mul_le_mul t (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    _ = N*H*H + 6*(N*H*H*M) := by ring
    _ ≤ extra N H M := by
      have w : N*H*H ≤ N*H*H*M := Nat.le_mul_of_pos_right _ p
      unfold extra
      nlinarith

theorem Permit.small (y : Permit n N H a b M κ D p₀ b₀)
    (h : 4*a+14 ≤ H) (r : q₁ ≤ H*H) :
    (stub).1*(n+q₁+1)+n*(4*a+24)*(M*M+1+1) ≤ extra N H M :=
  bound_extra y.space h y.active y.narrow r (y.low_stage h).tall

theorem Permit.room_rect (y : Permit n N H a b M κ D p₀ b₀)
    (r : q₁ ≤ H*H) :
    n ≤ extra N H M ∧ q₁ ≤ extra N H M ∧ n*q₁ ≤ extra N H M := by
  have a := y.active
  have t : 1 ≤ N := y.pos
  have f : 1 ≤ H*H := Nat.mul_pos y.highPos y.highPos
  have e : N*(H*H) ≤ extra N H M := by
    unfold extra
    rw [← Nat.mul_assoc]
    exact (by nlinarith [Nat.le_mul_of_pos_left (N*H*H) (show 0 < 8 by decide)] :
      N*H*H ≤ 8*N*H*H).trans (Nat.le_mul_of_pos_right _ a)
  exact ⟨y.cols.trans ((Nat.le_mul_of_pos_right N f).trans e),
    r.trans ((Nat.le_mul_of_pos_left _ t).trans e), (Nat.mul_le_mul y.cols r).trans e⟩


end NR15.Root.Shell
