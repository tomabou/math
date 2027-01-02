import NR15.Flag.LobbyScatter
import NR15.Flag.RefitSlab
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} 
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR53.Wedge.Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
    {P₀ P₁ P₂ : FamilyOut F (Fin n)}
    {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ζ : Upper (Fin n)} {N : Wedge.Form F (Fin n → F)}

open NR15.Root.Weave NR53.Wedge.Spin.Fold

open NR15.Root NR15.Root.Needles NR53.Postorder.Split


open NR15.Watch NR53.Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Prefixes
variable {ν : Fin n → Prop} {χ : Fin n → Bool}
    {M N₀ H₀ t₀ b₀ : ℕ} {D₀ : Postorder.Split.Table}


open NR53.Contacts.Remap
variable {g₀ : ℕ} {V : Grid F}

theorem row_count (a : rows ≤ n) : NR15.Compact.Size (Retie.lit n rows) n = rows := by
  have h : (enumerate (Retie.lit n rows) n).1 = NR15.Compact.Size (Retie.lit n rows) n :=
    (NR15.Compact.built (Retie.lit n rows) n).size
  rw [← h]
  exact ((enumerate_spec (Retie.lit n rows) n).named
    (P:=Bands.rowSet n (Retie.lit n rows)) (fun i => by simp [Bands.rowSet])
    (Observed.row_count a)).1

namespace Docket
variable (t : Docket a c f μ π σ rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t

set_option maxHeartbeats 950000 in
theorem turn
    (w : Refit.Scatter n rows N₀ H₀ M g₀ y)
    (u : Slice.Raw n (rowBits n rows) κ D₀ b)
    (rows_old : κ.1 ≤ 10*n) (len : D₀.1 ≤ H₀*H₀)
    (short : 4*M ≤ H₀) (active : 1 ≤ M)
    (h : ProtectedBase κ (Observed.stack n y).1 (report n rows y).1 (fun _ => False)
      (Prefixes.limit x (M*M)) (4*M) (axisChange μ (Observed.stack n y).2.1))
    (col : ∀ i, rowBits n rows (μ i) = rowBits n rows i)
    (l : NR15.Root.Match.Lined (rowBits n rows) (Slice.fullTable κ B) V) :
    Refit.Allowed n rows N₀ H₀ M g₀ (Refit.bare κ D₀ b) y x ∧
    NR15.Root.Match.Lined (rowBits n rows)
      (Slice.fullTable (report n rows y).1 (Spin.physical (forestForm N A₂)))
      (Refit.alter n rows H₀ M (Refit.bare κ D₀ b) y x V) := by
  have u₁ := t.served.ready.bound.toRaw
  have r := w.size.rank
  have ⟨a₁,c⟩ := t.scale r w.source
  have b₁ := w.size.fit
  have m := w.size.width
  have o := w.rank
  have h₁ : NR15.Compact.Size (Retie.lit n rows) n ≤ H₀*H₀ := by rw [row_count r];omega
  rw [← Retie.lit_bits] at u u₁ l col ⊢
  have a₀ : Refit.Free n N₀ H₀ (4*M) (Retie.lit n rows) (Refit.bare κ D₀ b) :=
    ⟨u,h₁,len,by omega,show κ.1 ≤ _ from by omega,len.trans b₁,by omega,short⟩
  have a₂ : Refit.Free n N₀ H₀ (4*M) (Retie.lit n rows) (report n rows y) :=
    ⟨u₁,h₁,show (report n rows y).2.1.1 ≤ _ from by omega,by omega,
      show (report n rows y).1.1 ≤ _ from by omega,
      show (report n rows y).2.1.1 ≤ _ from by omega,by omega,short⟩
  have l₀ := a₀.probe h.transfer.old (Refit.measured M x)
  have l₁ := Refit.Free.probe (κ:=(report n rows y).1) (D:=(report n rows y).2.1)
    (p₀:=(report n rows y).2.2) a₂ h.transfer.fresh (Refit.measured M x)
  refine ⟨⟨inferInstance,w,⟨inferInstance,_,_,l₀⟩,⟨inferInstance,_,_,l₁⟩⟩,?_⟩
  rw [t.changed]
  exact Refit.exchange_ok l₀ l₁ h.transfer ⟨t.served.shaved.valid,col⟩ l

end Docket
end NR15.Flag.Lobby
