import FastLDMI.Vine.Goal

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


theorem leaf_time {u₀ s₀ b α : ℕ} {x y : ℤ}
    (e : u₀ ≤ 500*b+s₀)
    (s : (s₀:ℤ) ≤ ↑(130*b:ℕ)+(rate:ℤ)*x)
    (w : x+↑α ≤ y) :
    (u₀:ℤ)+(rate:ℤ)*↑α ≤ ↑(1000*b:ℕ)+(rate:ℤ)*y := by
  have t := mul_le_mul_of_nonneg_left w (Int.natCast_nonneg rate)
  rw [mul_add] at t
  omega

theorem step_time {u₀ s₀ v₀ b α β₀ τ₁ : ℕ} {x y z : ℤ}
    (e : u₀ ≤ 500*b+s₀+v₀)
    (s : (s₀:ℤ) ≤ ↑(130*b:ℕ)+(rate:ℤ)*x)
    (g : (v₀:ℤ)+(rate:ℤ)*↑β₀ ≤ ↑τ₁+(rate:ℤ)*y)
    (w : x+y+↑α ≤ z) :
    (u₀:ℤ)+(rate:ℤ)*↑(α+β₀:ℕ) ≤ ↑(τ₁+1000*b:ℕ)+(rate:ℤ)*z := by
  have t := mul_le_mul_of_nonneg_left w (Int.natCast_nonneg rate)
  rw [mul_add,mul_add] at t
  rw [Nat.cast_add,mul_add]
  omega

theorem combine {t₁ t₂ p₁ p₂ z₁ z₂ n' : ℕ} {x y z : ℤ}
    (e : u ≤ 500*(v.len+1)+p+n')
    (s : (p:ℤ) ≤ ↑(130*(v.len+1):ℕ)+(rate:ℤ)*x)
    (g : (n':ℤ)+(rate:ℤ)*↑(t₂+p₂+z₂:ℕ) ≤ ↑(total v r)+(rate:ℤ)*y)
    (w : x+y+↑(t₁+p₁+z₁:ℕ) ≤ z) (o : Event V K) :
    (u:ℤ)+(rate:ℤ)*↑(t₁+t₂+(p₂+p₁)+(z₂+z₁):ℕ) ≤ ↑(total v (o::r))+(rate:ℤ)*z := by
  have k := step_time e s g w
  rw [show t₁+t₂+(p₂+p₁)+(z₂+z₁) = t₁+p₁+z₁+(t₂+p₂+z₂) by omega,
    show total v (o::r) = total v r+1000*(v.len+1) by rw [total,total,List.length_cons,Nat.mul_succ]]
  exact k


end
end FastLDMI.Vine
