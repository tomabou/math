import NR15.Root.MdShell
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
def between (n N H a b M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ : Mem Bool) (e : Bool) (V : Grid F) :=
  material n H M b₀ κ D p₀ (overOnly κ.1
    (tags (scaleAt n κ b₀ D (sort N H a))) (tags (scaleAt n κ b₀ D (sort N H b)))) e V

structure Permit (n N H a b M : ℕ) [NeZero n] (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (b₀ : Mem Bool) : Prop
    extends Slice.Layout n N H b M κ D p₀ b₀ where
  seen : Windowed (Bands.colors n b₀) κ D
  increasing : a ≤ b
  gap : 4*(b-a)+24 ≤ M*M

namespace Permit
variable (y : Permit n N H a b M κ D p₀ b₀)
include y

theorem stage : Match.Stage n N H M b₀ (Slice.compressed n κ D p₀ (dusk)) := by
  have v := (boundaries (N:=N) (H:=H) (a:=a) (b:=b) (b₀:=b₀) y.raw).partition
  exact ⟨v.straight y.raw,y.rank,v.le.trans y.runs,y.cols,
    v.le.trans (y.runs.trans y.room),y.active,y.narrow,fun i =>
      (window y.raw y.seen v y.pos i).trans y.gap⟩

theorem middle :
    Stacks n κ (fun k => ¬low₀ k) (mid₀) (fun k => ¬high₀ k) := by
  constructor
  · intro k _
    have q : high₀ k → low₀ k :=
      fun g => ⟨(Nat.mul_le_mul_left N y.increasing).trans_lt g.1,g.2⟩
    tauto
  exact fun _ _ x _ _ z u => z (upward _ _ u x.1)

theorem moved {e : Bool} (v : Match.Lined (χ₀) K V₁) :
    Match.Lined (χ₀)
      (Repair.transport (drive e (chain (Reel.step n κ) (mid₀) κ.1)) K)
      (between n N H a b M κ D p₀ b₀ e V₁) := by
  have z := (boundaries (N:=N) (H:=H) (a:=a) (b:=b) (b₀:=b₀) y.raw).partition
  rw [z.compressed y.raw]
  exact y.stage.moved v

theorem latter {e : Bool}
    (w : Match.Lined (χ₀) (if e then lowTable κ b₀ N H b K else lowTable κ b₀ N H a K) V₁) :
    Match.Lined (χ₀) (if e then lowTable κ b₀ N H a K else lowTable κ b₀ N H b K)
      (between n N H a b M κ D p₀ b₀ e V₁) := by
  have eq : lowTable κ b₀ N H b K =
      Slice.through κ (mid₀) (lowTable κ b₀ N H a K) κ.1 :=
    y.middle.transport y.raw le_rfl
  have q := y.moved (e:=e) w
  cases e
  · rw [eq]
    exact q
  change Match.Lined (χ₀)
    (Repair.transport (chain (Reel.step n κ) (mid₀) κ.1) (lowTable κ b₀ N H b K)) _ at q
  rw [eq,y.raw.undo] at q
  exact q

end Permit

def Qualified (n N H a b M : ℕ) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (b₀ : Mem Bool) : Prop :=
  ∃ _ : NeZero n, Permit n N H a b M κ D p₀ b₀

omit [NeZero n]
namespace Qualified
variable (y : Qualified n N H a b M κ D p₀ b₀)
include y

theorem exact : Exact n N H b M κ D p₀ b₀ := by
  obtain ⟨i,g⟩ := y
  exact ⟨i,g.toLayout⟩

theorem legal : Match.Legal n N H M b₀ (Slice.compressed n κ D p₀ (dusk)) := by
  obtain ⟨i,g⟩ := y
  exact ⟨i,g.stage⟩

end Qualified

end NR15.Root.Shell
