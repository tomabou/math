import NR15.Tier.WcMerge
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


theorem to_record (x : Recorded budget a α A₀ P σ init κ 0 π κ' 0 κ'.1 op) :
    Record a α A₀ P σ init κ 0 π κ' 0 κ'.1 op := by
  obtain ⟨β,U,A₁,Q,G,D,R,t,y,_,k,e,l⟩ := x.issued
  exact ⟨x.fees,x.length,β,U,A₁,Q,G,D,R,t,y,k,e,l⟩

theorem join_window [NeZero n] (g : Recorded budget a α A₀ P σ init κ 0 π κ' 0 κ'.1 op)
    (h : Branched.Aligned a α) (s : Branched.Twin a σ) (odd : ∀ i, σ i % 2 = 1)
    (external : ∀ i ∉ α.zone, P i = π i ∧ op i.val = (i.val,1,0)) :
    ∃ β Q A₁ G D O, Joined a α β P Q σ π A₀ A₁ G D O κ' op ∧
      BackOn α.zone budget P Q D := by
  obtain ⟨β,U,A₁,Q,G,D,R,t,y,b,k,e,l⟩ := g.issued
  let W := fun i => if i ∈ α.zone then Q i else P i
  obtain ⟨t',u⟩ := y.renew (Q':=W) t odd (fun _ m => (ite_eq_left m).symm)
  have outside (i) (m : i ∉ α.zone) : P i = W i := (ite_eq_right m).symm
  have area := u.move.size.trans h.zone
  refine ⟨β,W,A₁,G,D,R,⟨⟨area,e⟩,Forest.uniform s area.subset e,?_,outside,k.symm,
    ⟨U,t'⟩,u,?_⟩,b.change (fun _ _ => rfl) (fun _ m => (ite_eq_left m).symm)⟩
  · rw [u.move.size]
    exact fun i m => (outside _ m).symm.trans (external _ m).1
  intro i
  by_cases m : i ∈ α.zone
  · exact l i m
  exact (Line.self (external _ m).2).unchanged
    (funext (fun _ => (u.localGauge.outer (.inl m)).symm))


theorem back_total (b : BackOn α.zone budget P Q D) (o : ∀ i ∉ α.zone, P i = Q i)
    (v : ∀ i, 0 ≤ budget i) : ∀ i j, D⁻¹ i j ≠ 0 → Q j ≤ P i + budget i := by
  intro i j t
  by_cases h : i ∈ α.zone
  · exact b.fee i h j t
  rcases b.localD.side t with rfl|f
  · rw [o i h]
    exact le_add_of_nonneg_right (v i)
  exact (h f.1).elim

end NR53.Repair.Actual.Middle
