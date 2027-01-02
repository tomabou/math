import NR15.Tier.WdRenew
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


theorem replay_eq [NeZero n]
    (r : Replayed α P x κ A₀) (u : Replayed β Q y κ A₁)
    (l : x.2 = y.2) (e : α.zone = β.zone) : P = Q := by
  obtain ⟨_,a⟩ := r.kept
  obtain ⟨_,b⟩ := u.kept
  let file := emptyPage n 0 (fun _ => 0) y.2 κ
  funext i
  by_cases h : i ∈ α.zone
  · have v := Actual.Old.previous (y:=file) a.taped (by intro k t;omega)
      (fun j _ => congrFun l j.val) i h
    have w := Actual.Old.previous (y:=file) b.taped (by intro k t;omega)
      (fun _ _ => rfl) i (e ▸ h)
    rw [← r.size] at v
    rw [← u.size] at w
    exact v.symm.trans w
  rw [r.other _ h,u.other _ (e ▸ h)]
  exact congrFun l _

theorem import_sum [NeZero n] (u : Imported τ α P heads x κ M)
    (w : Replayed α Q x κ' B) : (∑ i, P i) = ∑ i, Q i := by
  obtain ⟨_,_,_,a,_⟩ := u.saved
  obtain ⟨_,b⟩ := w.kept
  have t := (charged a.taped).trans (charged b.taped).symm
  have k : ∑ i, (P i - Q i) = ∑ i ∈ zoneRows α, (P i - Q i) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ h
    have v := mt (in_zoneRows α i).mpr h
    rw [u.other _ v,w.other _ v,sub_self]
  rw [sum_sub_distrib,sum_sub_distrib,t,sub_self,sub_eq_zero] at k
  exact k

end NR53.Repair.Actual.Middle
