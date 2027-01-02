import NR15.Flag.MacroGrant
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


open Nested.Cut
variable {lit : Mem Bool} {a₀ W : ℕ} {w₀ : Set (Fin n) → Prop}
namespace Docket
variable (t : Docket a c f μ π σ rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t

set_option maxHeartbeats 1200000 in
theorem masked_wide
    (y₀ : Finished a c e f π σ rows y v B)
    (o : Origin c κ a e f ρ π σ M₁)
    (z : c.Lasting ρ σ) (l : Mixed.Spacious c)
    (pa : Partners a c μ)
    (a₁ : Charted n κ (rowBits n rows) y)
    (w : Wide n κ) (u : Matching.Loose (rowBits n rows) κ lit N₀ H₀ a₀)
    (e₀ : leafPrice n y = π)
    (c₀ : Matching.Rules n N₀ H₀ a₀ κ lit π ν)
    (old : Upper.Kept (orderTag n κ).Known true 0 c ρ π τ (signs (rowBits n rows)) P₀ A₀)
    (count : κ.1 = c.nodes) (ripe : Ripe c)
    (d₀ : Macro.WideDepth n κ N₀ H₀ b₀ rows t₀)
    (ticket : Tidy.LowInvoice n κ ν W N₀ H₀ a₀ lit)
    (r : Release.Room n rows N₀ H₀ y)
    (n₀ : 2*(n+H₀*H₀) ≤ N₀) (d₁ : 28*rows+5 ≤ H₀*H₀) (h₀ : 14 ≤ H₀)
    (v : 2*(M*M) ≤ H₀ → 4*(b₀+1)+5+t₀ ≤ H₀) :
    Refit.Scatter n rows N₀ H₀ M (4*(b₀+1)+5+t₀) y ∧
    Macro.WideDepth n (report n rows y).1 N₀ H₀ b₀ rows t₀ ∧
    Tidy.LowInvoice n (report n rows y).1 ν W N₀ H₀ a₀ lit ∧
    Tidy.backed κ lit N₀ H₀ a₀ ν B =
      Tidy.backed (report n rows y).1 lit N₀ H₀ a₀ ν (Spin.physical (forestForm N A₂)) ∧
    axisChange μ (Observed.stack n y).2.1 = 1 := by
  rcases d₀ with d|d
  · obtain ⟨h,a,g⟩ := t.masked_select y₀ o z l pa a₁ w u e₀ c₀ old count ripe d ticket r n₀ d₁ h₀ v
    exact ⟨h,Or.inl a,g⟩
  have dim := d.1
  have impossible : ¬2*(M*M) ≤ H₀ := by
    intro q
    have := v q
    have := Nat.le_mul_of_pos_left H₀ (show 0 < H₀ by omega)
    omega
  have e : Slice.Depth n κ (Weave.marked N₀ H₀ b₀ (rowBits n rows) κ) κ.1 :=
    fun _ => (card_filter_le _ _).trans_eq (card_range _)
  obtain ⟨h,_,g⟩ := t.masked_select (M:=M) y₀ o z l pa a₁ w u e₀ c₀ old count ripe e ticket r n₀ d₁ h₀
    (fun q => (impossible q).elim)
  exact ⟨{ h with shallow := fun q => (impossible q).elim }, Or.inr d,g⟩

end Docket
end NR15.Flag.Lobby
