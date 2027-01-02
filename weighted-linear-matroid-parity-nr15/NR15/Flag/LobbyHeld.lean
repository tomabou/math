import NR15.Flag.LobbyStored
import NR15.Flag.LobbyPass
import NR15.Flag.RefitRise
import NR15.Flag.RefitBelow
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

theorem distinct (u : NR15.Coat.Short χ κ) : NR15.Cedar.Distinct n κ := by
  intro k h l v e p
  exact u k h l v e (by simp [Old.pin,p])

theorem Finished.room (t : Finished a c e f π σ rows y v B)
    (a : rows ≤ n) (b : 8*rows+5 ≤ H₀*H₀)
    (u : 13*(n+1) ≤ N₀) (w : H₀*H₀ ≤ N₀) :
    Release.Room n rows N₀ H₀ y :=
  ⟨a,b,by omega,w,.runs u (by omega) t.usage⟩

namespace Docket
variable (t : Docket a c f μ π σ rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t

set_option maxHeartbeats 900000 in
theorem retained {T₁ : ℕ} (y₀ : Finished a c e f π σ rows y v B)
    (o : Origin c κ a e f ρ π σ T₁) (a₀ : Laid c κ e f π σ x)
    (z : c.Lasting ρ σ) (l : Mixed.Spacious c)
    (pa : Partners a c μ) (j : Prefixes.Pass n M₁ x y)
    (a₁ : Charted n κ χ x)
    (w : Wide n κ) (u : NR15.Coat.Short χ κ)
    (c₀ : LocalOrder n κ π ν (2*M₁+3))
    (eq : leafPrice n x = π)
    (p : M₁ ≤ M*M) (g : 1 ≤ M) :
    ProtectedBase κ (Observed.stack n y).1 (Release.report n rows y).1 ν (limit x M₁)
      (4*M) (axisChange μ (Observed.stack n y).2.1) := by
  have r : Approved (menu a c π (leafPrice n y) σ) f μ (leafPrice n y)
      (Front.paint n y.1.1) c.zone := by
    rw [y₀.last.paint]
    exact approved pa y₀.last.charges o.labels o.even z l
  obtain ⟨_,_,h,_⟩ := t.transcript
  exact j.retains_below a₀.depth y₀.last.levels a₁ w (distinct u) (by rwa [eq])
    h r y₀.source t.served p g

theorem issued (y₀ : Finished a c e f π σ rows y v B)
    (r : Release.Room n rows N₀ H₀ y)
    (a₁ : Charted n κ (rowBits n rows) x)
    (p : ProtectedBase κ (Observed.stack n y).1 (Release.report n rows y).1 ν (limit x M₁)
      M (axisChange μ (Observed.stack n y).2.1))
    (d₀ : Slice.Depth n κ (Weave.marked N₀ H₀ b₀ (rowBits n rows) κ) t₀)
    (v : 4*(b₀+1)+5+(t₀+M*M) ≤ H₀) :
    Release.Permission n rows N₀ H₀ (4*(b₀+1)+5+(t₀+M*M)) y ∧
    Slice.Depth n (report n rows y).1
      (Weave.marked N₀ H₀ b₀ (rowBits n rows) (report n rows y).1) (t₀+M*M) := by
  have h := (p.cover ν).rise a₁ p.held d₀
  have b : 0 < N₀ := by have := r.width;omega
  exact ⟨t.served.permit y₀.source r (Refit.stature b h) v,t.source_shadow.depth h⟩

end Docket
end NR15.Flag.Lobby
