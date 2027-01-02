import NR15.Root.LedgerAnswer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

open Hubs

variable {L₀ : List (Section I F)}
theorem shrink_signal {a : F} (w : a ≠ 0) (v : Reached K h T (a • f) S L₀ U) :
    Reached K h T f S L₀ U := by
  induction v with
  | stop _ z =>
    exact .stop _ fun i t => (mul_eq_zero.mp (show a * f i = 0 from z i t)).resolve_left w
  | head r m p c _ ih =>
    refine .head r m (fun x hx g n => p hx g (fun X u z => n X u ?_)) c ih
    intro y e b l
    apply z _ e _ l
    rw [smul_dotProduct,b,smul_zero]

variable {χ : I → Bool}

theorem ray_on (z : Ray K S f x) : Ray K S (trim S f) x :=
  ⟨z.rad,(trim_fst z.rad.1 _).trans z.orth,z.ne,fun _ m e =>
    z.gen _ m ((trim_fst m.1 _).symm.trans e)⟩

theorem tone_signal (g : Graded K χ Bool.not) (z : Ray K S f x) (m : MonoRow χ α (trim S f))
    (a : F) : ∃ d, MonoRow χ d (a • (K *ᵥ x)) := by
  obtain ⟨d,t⟩ := ray_mono g m (ray_on z)
  exact ⟨_,fun i n => mono_mul g t i fun h => n (by rw [Pi.smul_apply,h,smul_zero])⟩
variable {φ₁ : Fin s.1 ≃ ↥(mass e t P)}
variable (w : Shows id P (chosen e) (mass e t P) (weight e) u₁)
    (r₁ : Represents id K S (mass e t P) s φ₁ z₀)
include w r₁

variable (a₀ : Ok K h ρ T U R V e t P) (u₀ : Moved K t R V P e v)
    (p₀ : Flush K (mass e t P) B Z) (y₀ : Stack.Lists q P)
    (g₀ : Pointed id (mass e t P) s)
include a₀ u₀ p₀ y₀ g₀

theorem Shows.signal (p : j ∈ P ∩ V) (r : Scope id S n) :
    ∃ b : F, b ≠ 0 ∧ ∀ l ∈ S,
      answerAt (((s,u₁,z₀),q),n) (id l) (j+1) = (b • (K *ᵥ v j)) l := by
  obtain ⟨b,h,d⟩ := w.probe r₁ a₀ u₀ p₀ y₀ g₀ p
  refine ⟨b,h,fun l m => ?_⟩
  simp only [answerAt,answer,tab_in _ _ (r l m),d l m]

end NR15.Root.Ledger
