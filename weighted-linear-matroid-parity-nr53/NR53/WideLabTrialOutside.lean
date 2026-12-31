import NR53.WideLabTrialFinder
import NR53.WideLabTrialRejoin

/-! Only the price on a cut's own axes is needed to store its full operator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

variable {κ : Archive F (Fin n)} {o : ℕ}

open Wedge.Recover Deferred
variable {p₀ : ℕ} {τ : Fin n → Fin p₀ → Prop}
    {q₀ : Tagged F (Fin n) (Fin p₀)}
    {π₀ : Fin n → ℤ}

theorem at_price (m : d.Inside s j L P) (z : ∀ i ∈ L, d.price i = p i) :
    Legal p s (wall d L) := by
  intro i k h
  by_cases a : i ∈ L
  · by_cases b : k ∈ L
    · rw [← z _ a,← z _ b]
      exact wall_law m i k h
    rw [Form.skew,wall_miss b,LinearMap.zero_apply,neg_zero] at h
    contradiction
  rw [wall_miss a,LinearMap.zero_apply] at h
  contradiction

theorem at_pin (m : d.Inside s j L P) (z : ∀ i ∈ L, d.price i = p i)
    (a : j ∈ L) :
    Allowed p s j (vector j d L) := by
  intro i h
  by_cases e : i ∈ L
  · rw [← z _ a,← z _ e]
    exact approved m i h
  simp [vector,e] at h

structure Stamp (κ : Archive F (Fin n)) (o : ℕ) (root : Fin n → Fin n)
    (L : Set (Fin n)) (j : Fin n) (α : Spin.Structure (Fin n)) : Prop where
  zone : α.zone = L
  pairs : respects root α
  valid : o + α.nodes < κ.count
  pin : (κ.flags (o + α.nodes)).1 = (κ.axes j).val
  area : ∀ i, κ.zone (o + α.nodes) i ↔ i ∈ L

end NR53.Phys.Reader.Collect
