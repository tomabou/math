import NR15.Tier.UfCost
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


theorem BoardReady.changed (t : BoardReady τ A w L J l s α Q B) :
    s.run.changed.card ≤ 2*(s.changed p).card := by
  let f := fun x : Fin p × Bool => ((Branched.layout τ).leg x).val
  let L₀ := s.changed p ×ˢ (univ : Finset Bool)
  have u : s.run.changed ⊆ L₀.image f := by
    intro i a
    obtain ⟨i₀,i₁⟩ := Review.Data.changed_mem.mp a
    have e : s.run.width = n := t.width
    let x : Fin n := ⟨i,e ▸ i₀⟩
    change s.input.fees x.val ≠ (s.input.fill s.pairs).2.2 x.val at i₁
    rw [t.count] at i₁
    obtain ⟨j,z,b,g⟩ := Raise.changed_leg t.holds.names i₁
    exact mem_image.mpr ⟨(j,b),mem_product.mpr ⟨z,mem_univ _⟩,congrArg Fin.val g.symm⟩
  refine (card_le_card u).trans (card_image_le.trans ?_)
  simp [L₀,mul_comm]


theorem BoardReady.measure (t : BoardReady τ A w L J l s α Q B)
    (a : Raise.Allowed s)
    {W H : ℕ} (u : ∀ j ∈ s.run.active, s.run.cols j ≤ W)
    (h : ∀ j ∈ s.run.active, s.run.height j ≤ H) :
    s.measure ≤ s.base + 120000000*Observed.rate W H*(s.changed p).card := by
  rw [a.measure_eq]
  exact add_le_add le_rfl (Review.total_changed u h (a.ready.demand.trans t.changed))

theorem Lower.measure [NeZero n] (b : Lower τ A c L J l z x s K M)
    (a : Raise.Allowed s)
    {W : ℕ} (u : ∀ j ∈ s.run.active, s.run.cols j ≤ W) :
    s.measure ≤ s.base + 120000000*Observed.rate W s.cap*(s.changed p).card := by
  obtain ⟨_,_,_,_,h,_⟩ := b.board
  exact h.measure a u (fun j h => a.ready.cap h)

end NR53.Repair.Actual.Middle
