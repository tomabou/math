import FastLDMI.Harbor.Fork

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Harbor
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook


theorem trial_mul (w : Children n P Q C x B S Y₂)
    (k : Rotates C B (blockMap x.m Y₂) H)
    (d : Span (inside C) e)
    (s : ∀ i ∈ C, A h i = f i) :
    (A*H) h ∘ e = trial C x.m S f ∘ e := by
  rw [trial_view d, w.bridge_eq d,← k.2 d]
  have t : A.submatrix id e h = f ∘ e := funext fun _ => s _ (d.mem _)
  rw [← t]
  funext i
  exact congrFun (congrFun (External.multiply_in k.1.1 d A) h) i

local notation "mark₀" => (stamp C h l f (Store.toBed x))

theorem tested (w : Children n P Q C x B S Y₂)
    (d : Branch P (inside C) h q L l f x.toBed B)
    (k : Rotates C B (blockMap x.m Y₂) H)
    (s : Sent v m H (load v mark₀ X₀) X₁) (b : m < C.card) :
    Tested C x S f (X₁.2 (probe v C h)) := by
  have j := place_probe v (C:=C) ⟨h,d.center⟩ h
  rw [s.row _ (by omega)]
  have t : ∀ i ∈ C, (load v mark₀ X₀).2 (probe v C h) i = f i := by
    intro i r
    rw [load]
    dsimp only [index,stamp]
    rw [Matrix.updateRow_self,if_pos r]
  intro i r
  exact congrFun (trial_mul w k (Span.subtype (inside C)) t) ⟨i,r⟩

theorem rotated (w : Children n P Q C x B S Y₂)
    (d : Branch P (inside C) h q L l f x.toBed B)
    (k : Rotates C B (blockMap x.m Y₂) H)
    (s : Span (inside C) e) :
    (Veil.act mark₀ * H).submatrix e e = (Small.initial C x.m S h f).submatrix e e := by
  rw [w.initial_sub s d,bridge,Isle.diag_sub s]
  exact ((descend d).mul k w.old).2 s


end
end FastLDMI.Harbor
