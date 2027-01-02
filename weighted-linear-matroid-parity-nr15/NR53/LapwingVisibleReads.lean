import NR53.LapwingVisibleSet
import NR53.OrientFlip

/-! Restoration changes only hidden pairs. The visible part of a completed optimum is unchanged. -/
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
  {g₀ : Fin m → Prop}
open Substitute.Pool Ordinary
variable {i : Fin p} {stock : Stock F} {addr : Addr} {lit : Mem Bool}

theorem Atlas.Sound.marked_basis (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M) :
    ∃ K, Completed A K S ∧ 2 * cost w K = 2 * cost w J + o.offset D ∧
      K ∩ o.visible = J ∩ o.visible := by
  obtain ⟨E,Γ,β,t,d,g,a,v⟩ := u.dictionary
  obtain ⟨_,_,_,_,_,_,_,_,_,_,c₀,z⟩ := v.complete
    (blend_odd o.data.odd u.odd e c) d.off a u.legal
  obtain ⟨Y,h⟩ := Restart.restored_word g c₀
  refine ⟨_,(Restart.restored_form h (u.real E t) z).basis,
    Restart.realized_price u.rates h z,?_⟩
  ext i
  by_cases L : i ∈ o.visible
  · have off : i ∉ Y := by
      intro k
      exact u.visible_iff.mp L (z.hidden _ (h.mem_iff.mpr
        ((Branched.layout τ).real.mpr ⟨i,k,false,rfl⟩)))
    simp [Finset.mem_symmDiff,off]
  simp [L]

/-! Apply the visible exchange and preserve every hidden bit of the compressed selection. -/
def Atlas.Reads (o : Atlas F V n r p) (J : Selection p)
    (τ : Reprice.Task (Ordinary.Name p S) m) (Δ : Set (Fin m)) (K : Selection p) :=
  ∀ i, i ∈ K ↔
    (i ∈ J ∧ ¬((Branched.layout τ).leg (i,false) ∈ Δ ∧ i ∈ o.visible)) ∨
    (((Branched.layout τ).leg (i,false) ∈ Δ ∧ i ∈ o.visible) ∧ i ∉ J)

theorem Atlas.Reads.eq {Δ : Set (Fin m)}
    (d : o.Reads J τ Δ J₀) (g : o.Reads J τ Δ J₁) :
    J₀ = J₁ := by
  ext i
  exact (d i).trans (g i).symm

theorem Atlas.Sound.reads (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (singles : ∀ i, i ∈ W ↔ i ∈ (Branched.layout τ).cuts T)
    (v : ∀ i, i ∈ (Branched.layout τ).used K T ↔ i ∈ Z++W ∧ i ∉ c.hidden) :
    o.Reads J τ {i | i ∈ Z} (J ∆ K) := by
  intro i
  have h := v ((Branched.layout τ).leg (i,false))
  rw [Restart.used_iff,List.mem_append,singles] at h
  have notCut := ((Branched.layout τ).singles T).2 i false
  simp only [notCut,or_false,← u.visible_iff] at h
  simp only [mem_symmDiff,h,Set.mem_ofPred_eq]

end NR53.Wedge.Spin.Deferred.Ledger
