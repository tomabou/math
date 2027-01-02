import NR15.Root.HallKeys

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

open Pipe
variable {r₀ : ℕ → ℕ}
variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w

variable {μ : ℕ → ℕ} {Y₀₀ : Columns F}
open NR15.Root.Port
variable {b₀ b₁ : Gate.Board} {D₀ D₁ : Factors F} {w₀ : Mem Bool}
    (s : Slice R V (logical K e (incoming e)) (terminal K e (t true)) (terminal K e (t false))
      (Gate.rows b₀) (Gate.cols b₀) (Gate.axis b₀ D₀) a b H r₀)
    (g₁ : Pipe.Change b₀ b₁ D₁ (rewired T e P V)
      (survivors T e P R V ∩ H) (retained T e P V ∩ H) r₀)
    (u₀ : Pipe.Table (survivors T e P R V ∩ H) (retained T e P V ∩ H) r₀
      (Pipe.upper (afterTable B k₀ T e P)) (Gate.axis b₁ D₁))
include w s g₁ u₀

theorem Passage.apply (q : Keys V H e r₀ (Gate.family b₀))
    (y₀ : Written P (survivors T e P R V ∩ H) r₀ (echo K e t P) Y₀₀)
    (l₀ : Gate.Legal b₀ D₀) :
    Gate.Moves b₀ D₀ b₁ D₁ a b (plus r₀ P) (rewired T e P V)
      (Pipe.turn (Gate.axis b₀ D₀) (redirected K T e P V) (rewired T e P V)) Y₀₀ :=
  s.moves w.best w.turn (w.post s.light q y₀ u₀) (w.route_turn s.light q) g₁ l₀
    (fun _ v _ m => w.spark_project s.light v m)

theorem Passage.after_live (d : Gate.Settled b₁ D₁ w₀) :
    ∃ J, Fired B k₀ T e P R V J ∧ J ⊆ H ∧ Gate.rows (Gate.keep b₁ w₀) = plus r₀ J := by
  obtain ⟨h₀,y⟩ := light_of u₀ g₁.rows g₁.cols d
  exact ⟨_,w.lights_next s.light y,y.sub.trans inter_subset_right,h₀.symm⟩


end NR15.Root.Hall
