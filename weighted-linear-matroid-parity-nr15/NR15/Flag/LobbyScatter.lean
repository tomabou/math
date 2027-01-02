import NR15.Flag.LobbyHeld
import NR15.Flag.RefitScatter
import NR15.Flag.RefitDuplex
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

namespace Docket
variable (t : Docket a c f μ π σ rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t

theorem sorted (v : Observed.Source n rows y) :
    NR15.Canopy.Sorted n (report n rows y).1 :=
  ((sorted_raw v).trim t.served.shaved.trace).same t.source_shadow.1
    (fun k h => (t.source_shadow.2 k h).area)

theorem upper :
    Mid.Shelf.Ok (sheets n rows y V₀ names virtual) ζ (effective c.zone f) f
      (actual n y) q (rowBits n rows) P₂ A₂ N := by
  have v := t.served.ready.upper
  rw [t.zone] at v
  exact v

theorem changed :
    Spin.physical (forestForm N A₂) =
      Repair.transport (axisChange μ (Observed.stack n y).2.1) B := by
  rw [t.served.renewed.board,t.served.shaved.stored,t.physical]

theorem scale (h : rows ≤ n) (s : Observed.Source n rows y) :
    (report n rows y).1.1 ≤ 10*n ∧ (report n rows y).2.1.1 ≤ 4*rows+2 := by
  have w : (report n rows y).2.1.1 ≤ 4*#(Bands.rowSet n (Retie.lit n rows))+2+0 :=
    t.served.license.valid.result.2
  rw [Observed.row_count h] at w
  exact ⟨t.source_shadow.1.symm.le.trans (short_enough s t.served.shaved.trace),w⟩

set_option maxHeartbeats 900000 in
theorem scatter
    (y₀ : Finished a c e f π σ rows y v B)
    (a₀ : Laid c κ e f π σ x)
    (a₁ : Charted n κ (rowBits n rows) x)
    (w : Wide n κ) (u : NR15.Coat.Short (rowBits n rows) κ)
    (j : Prefixes.Pass n M₁ x y)
    (d₀ : Slice.Depth n κ (Weave.marked N₀ H₀ b₀ (rowBits n rows) κ) t₀)
    (r : Release.Room n rows N₀ H₀ y)
    (n₀ : 2*(n+H₀*H₀) ≤ N₀) (d₁ : 28*rows+5 ≤ H₀*H₀) (h₀ : 14 ≤ H₀)
    (v : 2*(M*M) ≤ H₀ → 4*(b₀+1)+5+(t₀+(5*M₁+4)) ≤ H₀) :
    Refit.Scatter n rows N₀ H₀ M (4*(b₀+1)+5+(t₀+(5*M₁+4))) y ∧
    Slice.Depth n (report n rows y).1
      (Weave.marked N₀ H₀ b₀ (rowBits n rows) (report n rows y).1) (t₀+(5*M₁+4)) := by
  obtain ⟨_,_,h,_⟩ := t.transcript
  have b := charted_raw h y₀.source y₀.last.levels
  have z := t.served.shaved.trace
  have p := after_trim a₁ (j.held a₁ b a₀.depth) (distinct u) w z
  have x₀ := Refit.deep (T₁:=5*M₁+4) a₁ p (fun _ => Nat.sub_le ..) (by
    intro i
    apply (trace_le z i).trans
    rw [← (b.slots i).size]
    exact j.depth (a₀.depth i) (y₀.last.levels i)) d₀
  have q : 0 < N₀ := by have := r.width;omega
  exact ⟨⟨y₀.source,r,t.served.license,n₀,d₁,h₀,short_enough y₀.source z,
    fun m => t.served.permit y₀.source r (Refit.stature q x₀) (v m)⟩,
    t.source_shadow.depth x₀⟩

end Docket
end NR15.Flag.Lobby
