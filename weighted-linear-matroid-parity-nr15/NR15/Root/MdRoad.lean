import NR15.Root.MdInsides
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Road
open NR15.Root.Shell NR15.Root.Carve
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

def go (n N H a b M : ℕ) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (b₀ : Mem Bool) (V : Grid F) :=
  transfer n N H b M κ D p₀ b₀ false (Shell.between n N H a b M κ D p₀ b₀ false V)
def back (n N H a b M : ℕ) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (b₀ : Mem Bool) (V : Grid F) :=
  Shell.between n N H a b M κ D p₀ b₀ true (transfer n N H b M κ D p₀ b₀ true V)
variable (y : Permit n N H a b M κ D p₀ b₀)
include y

theorem out (v : Match.Lined (χ₀) (lowTable κ b₀ N H a K) V₁) :
    Match.Lined (χ₀) (fullTable κ K) (go n N H a b M κ D p₀ b₀ V₁) :=
  y.toLayout.transfer_ok (e:=false) (y.latter (e:=false) v)

theorem come (v : Match.Lined (χ₀) (fullTable κ K) V₁) :
    Match.Lined (χ₀) (lowTable κ b₀ N H a K) (back n N H a b M κ D p₀ b₀ V₁) :=
  y.latter (e:=true) (y.toLayout.transfer_ok (e:=true) v)

local notation "total" => Filtered.chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)
local notation "middle" => restAt n κ b₀ N H a

theorem lifting (K : Matrix (Fin n) (Fin n) F) :
    fullTable κ (transport (total) K) = K ∧
      lowTable κ b₀ N H a (transport (total) K) = transport (middle) K := by
  constructor
  · change transport (total)⁻¹ _ = _
    rw [transport_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (y.raw.charge (fun _ => True))),transport_one]
  change transport (passing n κ b₀ N H a)⁻¹ _ = _
  have t := restore_eq (a:=a) (N:=N) (H:=H) (b₀:=b₀) y.raw
  have q : IsUnit (passing n κ b₀ N H a) := y.raw.charge _
  rw [transport_comp,t,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp q),
    Matrix.one_mul]

theorem direct (v : Match.Lined (χ₀) (transport (middle) K) V₁) :
    Match.Lined (χ₀) K (go n N H a b M κ D p₀ b₀ V₁) := by
  obtain ⟨u,r⟩ := lifting y K
  rw [← r] at v
  exact u ▸ out y v

theorem reverse (v : Match.Lined (χ₀) K V₁) :
    Match.Lined (χ₀) (transport (middle) K) (back n N H a b M κ D p₀ b₀ V₁) := by
  obtain ⟨u,r⟩ := lifting y K
  have w : Match.Lined (χ₀) (fullTable κ (transport (total) K)) V₁ := by rwa [u]
  rw [← r]
  exact come y w

theorem front (v : Match.Lined (χ₀) K V₁) :
    Match.Lined (χ₀) (transport (middle)⁻¹ K) (go n N H a b M κ D p₀ b₀ V₁) := by
  apply direct y
  have q : IsUnit (middle) := y.raw.charge _
  rw [transport_comp,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp q),transport_one]
  exact v

omit y
omit [NeZero n]
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


theorem paid_go (δ₀ : 0 < δ)
    (v : ∀ i, Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (V : ι → Grid F) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,false)) (fun i => go (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (V i)) (fun i => Slice.price δ (N₀ i) (H₀ i) (M₀ i)) := by
  have z := Shell.paid_open δ₀ v V (fun _ => false)
  exact ((Paid.input.fst.fst.pair z).pair Paid.input.snd.snd).seq
    (paid_transfer δ₀ (fun i => (v i).exact) _ (fun _ => false))

theorem paid_back (δ₀ : 0 < δ)
    (v : ∀ i, Qualified (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i))
    (V : ι → Grid F) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,true)) (fun i => back (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (V i)) (fun i => Slice.price δ (N₀ i) (H₀ i) (M₀ i)) := by
  have z := paid_transfer δ₀ (fun i => (v i).exact) V (fun _ => true)
  exact ((Paid.input.fst.fst.pair ((Paid.input.fst.pair Paid.input.snd.snd).seq z)).pair
    Paid.input.snd).seq (Shell.paid_open δ₀ v _ (fun _ => true))

end NR15.Root.Road
