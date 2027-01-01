import FastLDMI.Harbor.Launch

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


def cascade (v : Axis V) (r : List (Event V K)) (X : Ink V K) :=
  r.foldl (fun Y o => Harbor.load v o Y) X

@[simp] theorem empty (v : Axis V) (X : Ink V K) : cascade v [] X = X := rfl
theorem cons (v : Axis V) (o : Event V K) (r : List (Event V K)) (X : Ink V K) :
    cascade v (o::r) X = cascade v r (Harbor.load v o X) := rfl

theorem down_cons (o : Event V K) (r : List (Event V K)) :
    Ridge.action false (o::r) = Veil.act o * Ridge.action false r := rfl

theorem table (v : Axis V) (r : List (Event V K)) (X : Ink V K) :
    (cascade v r X).1 = (move (Ridge.action false r) X).1 := by
  induction r generalizing X with
  | nil => rw [empty,show Ridge.action false ([] : List (Event V K)) = 1 from rfl,move_id]
  | cons o r ih => rw [cons,ih,down_cons,← move_twice];rfl

theorem holds (w : Shear.Legal J o) (t : Stays C H) (d : Disjoint C J) :
    o.row ᵥ* H = o.row := by
  have r : Veil.act o o.hub = o.row := updateRow_self ..
  funext j
  change (Matrix.of (fun _ : V => o.row) * H) o.hub j = _
  by_cases g : j ∈ C
  · rw [← r]
    change (Veil.act o * H) o.hub j = _
    rw [Crest.on_left (stays_act w) t.1 d g,(stays_act w).2 (disjoint_left.mp d g)]
    have a : o.hub ∉ C := disjoint_right.mp d (w.scope w.hub)
    rw [Matrix.one_apply_ne (by exact fun u => a (u ▸ g))]
    exact by_contra fun z => a ((t.1 z).mpr g)
  exact Crest.on_right t g (Matrix.of fun _ : V => o.row) _


end
end FastLDMI.Spring
