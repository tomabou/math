import NR53.DunlinAtlasDictionary

/-! The matrix read by the next search is complete for every tight set, including all possible ties behind a cut. -/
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

theorem Atlas.Sound.reflects
    {τ : Reprice.Task (Ordinary.Name p (Substitute.Pool.chosen r l.2)) m}
    (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (ref : 2 * cost w K = 2 * cost w J + o.offset D)
    (st : Stacked R x P) (par : Parallel Q (Join P (others R g₀)))
    (v : matrixForm W₀.form = M) (b : Stock.axisPrice m x = q) :
    Stock.Reflects (l:=l) R x g₀ (Restart.Units τ) A w L K := by
  obtain ⟨E,Γ,β,t,d,g,a,s⟩ := u.dictionary
  exact Restart.period_root st par v b g (d.zone.symm.trans u.names.zone) s
    (blend_odd o.data.odd u.odd e c) d.off a u.legal u.rates u.unit (u.real E t) ref

end NR53.Wedge.Spin.Deferred.Ledger
