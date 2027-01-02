import NR15.Pane.Scope

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pane

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}

variable {M' N' : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem local_pull (p₀ : Pulls D N (Gauge.relabel M G))
    (t : Scope L M M') (v : Scope L N N')
    (m : ∀ i ∈ L, Within L (N (axis F i))) (g : Internal a G)
    (q : Handoff.Inside L a) :
    Pulls (cut L D) N' (Gauge.relabel M' (cut L G)) := by
  suffices h' : (Matrix.toLin' (cut L D)ᵀ).comp N' = Gauge.relabel M' (cut L G) from
    fun x => DFunLike.congr_fun h' x
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply]
  change (cut L D)ᵀ *ᵥ N' (axis F i) = M' ((cut L G)ᵀ *ᵥ axis F i)
  by_cases y : i ∈ L
  · rw [v.on i y,transpose_at y,(rows_in g q y).same t.on]
    have o : (Matrix.toLin' (cut L D)ᵀ) (N (axis F i)) = Matrix.toLin' Dᵀ (N (axis F i)) :=
      (m i y).same (fun j z => transpose_at z D)
    exact o.trans (p₀ _)
  rw [v.off i y,transpose_off y,transpose_off y,t.off i y]

theorem win (u : IsUnit D) (v : Internal a D) (g : Handoff.Inside L a) (w : 0 ≤ t₀)
    (f : Carries p p' D)
    (m : ∀ i ∈ L, ∀ j, D⁻¹ i j ≠ 0 → p' j ≤ p i + t₀) :
    Radius.Window (clamp L p) (clamp L p') (cut L D) t₀ := by
  obtain ⟨l,h⟩ := invert u v g
  refine ⟨l,one_side v g w (fun i _ j z => (f _ _ z).trans (by omega)),?_⟩
  rw [h]
  exact one_side (internal_inverse v) g w m

theorem inside_root (u : Roots root a χ p h K M) (g : Handoff.Inside L a) :
    Handoff.Inside L root := by
  intro i j e
  have h : a j = a i := (u.trees _ (u.fixed i)).closed i rfl j e
  exact g _ _ h.symm


end NR15.Pane
