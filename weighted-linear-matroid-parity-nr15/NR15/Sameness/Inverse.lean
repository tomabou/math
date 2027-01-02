import NR15.Sameness.Restrict

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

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
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}

theorem Comparable.reverse (z : Comparable A₀ A₁ H₀ H₁ D G root)
    (h : Radius.Window p p' D t₀) :
    Comparable A₁ A₀ H₁ H₀ D⁻¹ G⁻¹ root := by
  have v := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp z.unit)
  refine ⟨isUnit_nonsing_inv_iff.mpr z.unit,internal_inverse z.pair,?_,?_⟩
  · have t := Gauge.retained z.link G⁻¹
    rw [v,Gauge.relabel_one] at t
    intro x
    rw [← t x,mulVec_mulVec,← transpose_mul,h.forward,transpose_one,one_mulVec]
  rw [z.chart,transport_comp,v,transport_one]

theorem transfer (q : Roots root c.pin χ p c.pole K M)
    (a₀ : File root c π p s (Uncut.change K M) M L κ α)
    (q' : Roots root c'.pin χ' p' c'.pole C N)
    (a₁ : File root c' π' p' s (Uncut.change C N) N L κ' β)
    (b : Handoff.Inside L c.pin) (b' : Handoff.Inside L c'.pin)
    (link : Pulls D N (Gauge.relabel M G)) (i : Internal root G) (u : IsUnit G)
    (j : C = transport D K) :
    ∃ P Q A₀ A₁,
      Kept (Branched.orderTag n κ).Known false 0 α π (clamp L p) s P A₀ ∧
      Kept (Branched.orderTag n κ').Known false 0 β π' (clamp L p') s Q A₁ ∧
      Comparable A₀ A₁ (Pane.link c.pin L q.alt) (Pane.link c'.pin L q'.alt)
        (Pane.cut L D) (Pane.cut L G) root := by
  obtain ⟨P,A₀,f,a⟩ := a₀.saved
  obtain ⟨Q,A₁,k,y⟩ := a₁.saved
  have r := Pane.inside_root q b
  refine ⟨P,Q,A₀,A₁,f,k,(Pane.invert u i r).1,Pane.loc i L,
    Pane.local_pull link (Pane.scope a₀ f) (Pane.scope a₁ k) ?_ i r,?_⟩
  · intro x t
    exact (q'.localMap x).widen fun z w => (b' z x w).mpr t
  rw [Pane.equation q b a₀ f a,Pane.equation q' b' a₁ k y,← Pane.core_move i r,j,
    link.change,Gauge.relabel_chart]

end NR15.Sameness
