import FastLDMI.Spring.Time

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spring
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

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}

open Small.Code


variable [DecidableEq K]

def run (T : MM.Seed) (v : Axis V) (E : Finset V) (M a : ℕ) (q : V → ℤ)
    (r : List (Event V K)) (X : Ink V K) := do
  let Y ← Atlas.lower T v E M a q r X
  let S ← collect v E
  let A ← Pulse.snd Y
  let Z ← trials v S A r
  let B ← Pulse.fst Y
  Pulse.join B Z

theorem run_ok (F₀ : Current.Layout T K v v E M a (M^2) β R)
    (s : Ridge.Stack E r q (heat (r.map snap))) (d : r.length ≤ R*M)
    (g : r.length ≤ a) (u : ∀ p, heat (r.map snap) p ≤ R+2*t/M^3)
    (X : Ink V K) :
    (run T v E M a q r X).Ensures (fun Y => Y = cascade v r X)
      (11*Current.stepFee β R (M^2*a+t)) := by
  have h := Atlas.lower_ok F₀ s d g u X
  have k := special F₀ d g
  have x : Current.stepFee β R (M^2*a) ≤ Current.stepFee β R (M^2*a+t) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have m := trials_le v (listing v E) (X.2 * Ridge.action false r) r
  rw [Small.Code.len] at m
  unfold run
  refine Ensures.mono (n:=10*Current.stepFee β R (M^2*a+t)+1+
    (3+v.len*27+1+(3+(cost v.len E.card r.length+1+(3+4))))) ?_ (by omega)
  apply h.then_do
  rintro _ rfl
  apply after_time (collect_le ..)
  apply after_time (n:=2) le_rfl
  apply Pulse.fixed (trials_val s.ok v X) m
  apply after_time (n:=2) le_rfl
  exact ⟨Prod.ext (table v r X).symm rfl,le_rfl⟩


end
end FastLDMI.Spring
