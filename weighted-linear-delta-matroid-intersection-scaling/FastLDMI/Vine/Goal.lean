import FastLDMI.Vine.Write

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Vine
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
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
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


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}


open Orchard
variable {c₀ c₁ : ℕ} {Z₄ : V → Matrix V V K}

open Water River
variable {w : Work V K} {v₁ v₂ : Pulse (Family V K)} {r₀ : River.Page V K}
   {rs₀ : List (River.Page V K)} {X₄ X₅ X₆ : Ink V K}

variable [DecidableEq K] {d₁ d₂ : Pulse (Roll V K)}


structure Control (v : Axis V) (M R level rate : ℕ) (P Q : Input V K)
    (D E : Finset V) (j : V) (w : Work V K) : Prop where
  wide : 3 ≤ M
  ground : v.len ≤ M^2
  large : E.card ≤ 2^R
  marked : j ∈ D
  next : Next level E
  small : Contract v M R level rate P Q D w

theorem Control.ready (c₀ : Control v M R level rate P Q D E j w)
    (u : Frame M R P Q D E C h q L l f x B) (g : j ∈ C) : Brook.Ready M R E.card D E C j :=
  ⟨by have := c₀.wide;omega,u.sub,rfl,u.big.wide.le,(card_le_card u.sub).trans c₀.large,
    g,c₀.marked⟩

def total (v : Axis V) (r : List (Event V K)) := 1000*(v.len+1)*r.length

/-- Cost of this preparation and of the eventual two replays.
    The bare dimension terms are charged by the outer call. -/
def Printed (v : Axis V) (M R level rate : ℕ) (P Q : Input V K) (D E : Finset V) (j : V)
    (seed : Store V K) (C : Finset V) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (τ : Twig V K) (r : List (Event V K)) (t : ℕ) (X : Ink V K) (d : Pulse (Roll V K)) :=
  ∃ y Y N H l₀ p z, River.Flow M E.card D E v Q.mate ∅ seed d.val.1 d.val.2 C y Y l₀ p z ∧
    Fixed M D P Q C h q L τ y N H ∧ Sent v C.card H X Y ∧
    (l₀.length:ℤ) = Amber.height r ∧
    (d.time:ℤ) + (rate:ℤ)*↑(t+p+z:ℕ) ≤ ↑(total v r) +
      (rate:ℤ)*amount M R level D E C Q.mate j (tree h q τ) y (Amber.height r)


end
end FastLDMI.Vine
