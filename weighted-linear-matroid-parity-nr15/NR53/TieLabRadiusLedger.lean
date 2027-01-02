import NR53.TieLabRadiusPrincipal
import NR53.DunlinAtlasRoot
import NR53.WideLabLedgerPass
import NR53.WideLabTrialUnique

/-! The chain of lower actions is supported entirely on hidden axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
open Skew.Hubs Front Phys NR53.Branched.Rescan.Period Recovery.Extract
variable {I G₀ : Type} [Fintype I] {W₀ : Family F (Fin m) I}
  {R : Hubs W₀ G₀} {x : Cabinet F} {P : G₀ → FamilyOut F (Fin m)}
  {g₀ : Fin m → Prop} {l : Ordinary.Answer}
open Wedge.Spin.RangeTest
variable {S₀ G₁ : Set G₀} {L₁ : Set (Fin m)}

section
variable {B : Base V n} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P₀ : V → Tagged F (Fin n) (Fin p)} {τ₀ : Fin n → Fin p → Prop}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {j₁ : V → Fin m} {δ₀ : V → Act F m} {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}

theorem Shelved.preserves (z : Shelved e B D P₀ τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (q : Synced e B D c ρ π χ) (k : c.hidden ⊆ L₁) (l : List V) :
    Preserves (chain z.base U₀ δ₀ l) L₁ := by
  induction l with
  | nil => intro x h;exact h
  | cons g l ih =>
    rw [chain]
    have r : (e ⁻¹' B.area g) ⊆ L₁ := fun i v => k ((q.hidden i).mpr ⟨g,v⟩)
    exact Preserves.trans (fun _ v => (z.effect g).1 r v) ih

end

/-! Retain the chosen rival even if the stored real optimum differs behind cuts. -/
theorem Atlas.Sound.probe (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (ref : 2 * cost w J₀ = 2 * cost w J + o.offset D)
    (v : Tight A w L J₀ S K T) (part : UnionOf c.full L₁)
    (hide : c.hidden ⊆ L₁) (keys : Restart.Witness.Restricted (Branched.layout τ) L₁ (J ∆ K)) :
    ∃ y ∈ generatedBy Q,
      RangeTest.probe (exactForm q M) ((Branched.layout τ).removed T) L₁ y ≠ 0 := by
  obtain ⟨E,_,β,t,d,g,a,s⟩ := u.dictionary
  obtain ⟨_,b⟩ := u.build
  obtain ⟨_,_,_,_,z⟩ := o.data.current u.path u.synced
  have f : Preserves E L₁ := by
    rw [t.same (z.tracked o.order)]
    exact z.preserves u.synced hide o.order
  exact Restart.Witness.alternative g (d.zone.symm.trans u.names.zone) s
    (blend_odd o.data.odd u.odd e c) d.off a u.legal u.rates u.unit (u.real E t)
    ref v (f.trans (preserve_upper b part)) hide keys

end NR53.Wedge.Spin.Deferred.Ledger
