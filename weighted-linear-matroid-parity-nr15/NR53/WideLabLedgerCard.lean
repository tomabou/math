import NR53.WideLabLedgerOrigin
import NR53.WideLabLedgerTransfer
import NR53.WideLabPanelIssue

/-! Every surviving projected sample is a genuine response of the restricted installed family. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
open Deferred Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ : Set V₀} {J₀ : Finset R₀} {X : List I} {Y : List J} {Δ : Set I}

theorem transfer_send (u : L ⊆ Set.range e)
    (r : Realizes (stretch p (e i) 1) s P₀ (stars F (e i) L))
    (r' : Realizes (stretch (p ∘ e) i 1) (s ∘ e) Q₀ (stars F i (e ⁻¹' L)))
    (place : Located P₀ L) (f : Projects e P₀ Q₀)
    (t : Tracks e B G) (t' : Tracks e B' G')
    (v : send P₀ p s (e i) (e j) B B' 0 0 x y)
    (n : push (take F e) y ≠ 0) :
    send Q₀ (p ∘ e) (s ∘ e) i j G G' 0 0
      (push (take F e) x) (push (take F e) y) := by
  obtain ⟨x,y,b,rfl,rfl⟩ := v
  have px := place b
  have py := support_of_exposure (r.bound b).1 px
  rw [tracks_take t' u py] at n
  have q : push (take F e) y ≠ 0 := fun a => n (by rw [a,map_zero])
  have d := take_realizes u i r
  rw [stretch_at] at d
  have a (q : I → ℤ) : gap (e i) (e j) q = gap i j (q ∘ e) := by
    simp [gap,switch,e.injective.eq_iff]
  rw [a,a] at b
  exact ⟨_,_,parallel_tight (fun w z => (f.read w z).symm) d r'
    ⟨x,y,b,rfl,rfl⟩ q,tracks_take t u px,tracks_take t' u py⟩

/-! A cut card describes the actual lower structure and its source labels independently of later pin choices. -/
structure Card (τ : I → R₀ → Prop) (T : Tagged F I R₀) (L : Set I) (a : I)
    (π p s : I → ℤ) (α : Structure I) (B : D ≃ₗ[F] D) : Prop where
  zone : α.zone = L
  hidden : ∃ (P : FamilyOut F I) (U : D ≃ₗ[F] D) (A : Form F V) (v : V) (h : v a = 1),
    Built false α π p s P U ∧ Legal p s A ∧ Allowed p s a v ∧
    (∀ i ∉ L, A.val (axis F i) = 0) ∧ (∀ i ∉ L, v i = 0) ∧
    B = U.trans (liftAt A a v h) ∧
    Realizes (stretch p a 1) s (installed P p A a v) (stars F a L) ∧
    ∀ b B₀ G J x y, send (T J) p s a b B₀ G 0 0 x y → y ≠ 0 →
      send (installed P p A a v) p s a b B₀ G 0 0 x y ∧
      ∃ X, Origin L (footprint τ J) (B.trans B₀) x X

end NR53.Wedge.Spin.Crop
