import NR15.Tier.WcIssue
import NR15.Tier.UfBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}


open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}


variable {budget init σ : Fin n → ℤ} {file₀ : Refill.File F}
open NR15.Radius


def spikes (s : Raise.Batch F) (g : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => g i = g j ∧ j.val ∈ s.run.changed)

def pulseAt (s : Raise.Batch F) (g : Fin n → Fin n) (i : Fin n) : ℤ :=
  8 * ((spikes s g i).card:ℤ)

theorem pulse_same (s : Raise.Batch F) (h : g i = g j) : pulseAt s g i = pulseAt s g j := by
  simp only [pulseAt,spikes,h]

theorem pulse_nonneg (s : Raise.Batch F) (g : Fin n → Fin n) (i : Fin n) :
    0 ≤ pulseAt s g i := by unfold pulseAt; positivity

theorem pulse_small (s : Raise.Batch F) (g : Fin n → Fin n) (i : Fin n) :
    pulseAt s g i ≤ 8 * (s.run.changed.card:ℤ) := by
  have h : (spikes s g i).card ≤ s.run.changed.card := by
    refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    exact fun _ m => (mem_filter.mp m).2.2
  unfold pulseAt
  omega

theorem BoardReady.quota [NeZero n]
    (t : BoardReady τ A (s.oldCost p c) L J l s α Q B) (b : Keyed α g) :
    Quota α (pulseAt s g) (leafValues n s.start) (s.run.start n) := by
  constructor
  · intro i _
    change (s.input.fill s.pairs).2.2 i.val ≤ s.input.fees i.val + 8
    rw [t.count]
    exact Raise.small_increase t.holds.names _
  intro i h S w
  have u : S ⊆ spikes s g i := by
    intro j m
    obtain ⟨_,e,r⟩ := w j m
    refine mem_filter.mpr ⟨mem_univ _, (b i h j).mp e,Review.Data.changed_mem.mpr ⟨?_,r⟩⟩
    exact j.isLt.trans_eq (show n = s.run.width from t.width.symm)
  have := card_le_card u
  unfold pulseAt
  omega

end NR53.Repair.Actual.Middle
