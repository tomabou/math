import NR53.WideLabUpperWaveReady
import NR53.RestartSorted

/-! Every real and virtual representative stays inside its visible support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader

open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}

theorem same_hidden (d : Labels root ρ c) (h : i ∈ c.hidden) : root i = ρ i := by
  induction c with
  | real => exact h.elim
  | cut => exact (d i h).1
  | merge _ _ a b => exact (show _ ∨ _ from h).elim (a d.1) (b d.2)
  | rise _ _ a => exact a d h

theorem real_in (d : α.Pairs (localName root)) (h : i ∈ α.zone) : root i ∈ α.zone := by
  induction α with
  | void => exact h.elim
  | pair j k =>
    obtain ⟨a,b,_⟩ := d
    rcases (show i = j ∨ i = k from h) with rfl|rfl
    · exact .inl a
    · exact .inl b
  | merge _ _ a b =>
    exact (show _ ∨ _ from h).imp (fun t => a d.1 t) (fun t => b d.2 t)
  | stretchBy _ _ a => exact a d h

theorem Labels.inside (d : Labels root ρ c) (g : Upper.Build r c ρ π p s P₀ A₀)
    (h : i ∈ c.zone) : root i ∈ c.zone := by
  induction g with
  | real => exact real_in d h
  | cut _ a v _ _ => rw [same_hidden d h,v i h];exact a
  | merge _ _ _ a b =>
    exact (show _ ∨ _ from h).imp (fun t => a d.1 t) (fun t => b d.2 t)
  | raise _ _ _ _ _ _ _ _ _ a => exact a d h
  | adjust _ _ f a => exact a (d.congr (fun i t => (f i t).2.2.2.symm)) h

end NR53.Branched.Refill
