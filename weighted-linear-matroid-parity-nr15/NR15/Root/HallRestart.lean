import NR15.Root.HallReopen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.restart {W : ℕ → Finset I}
    (s : Light R V (logical K e (incoming e)) H) (g : Fired B k₀ T e P R V J)
    (r : Moved K t R V P e v)
    (z : Casts B k₀ (change P V e) (reserve k₀ T e) (fun i => K *ᵥ v i) W) :
    Reopen B k₀ ρ (axesNext k₀ T e P V J) (U \ coins P V e)
      (rowsNext k₀ T e P R V J) (liveNext k₀ T e P V J) J (current k₀ T e P) (change P V e) W ∧
    (axesNext k₀ T e P V J ∪ pending (change P V e) W) ⊆ T ∧
    (∀ X ⊆ T, Path.Choice k₀ id X → ∀ Q ⊆ U \ coins P V e, Nonsingular B (X ∪ Q) →
      X ⊆ axesNext k₀ T e P V J ∪ pending (change P V e) W) := by
  obtain ⟨b,d⟩ := w.lights s g
  have c := w.channel r (w.motion s) g.sub (fun _ m => w.fired s g m)
  have y := w.route.after
  have a := w.away
  rw [← w.divide] at y a
  have t := c.opened w.raw_next b z d y a
  rw [kept_sources] at t
  refine ⟨t,(c.final_sub z w.raw_next).trans w.divide.subset,?_⟩
  intro X u x Q p n
  exact c.remain z w.raw_next b y a (u.trans w.divide.symm.subset) x p n

end NR15.Root.Hall
