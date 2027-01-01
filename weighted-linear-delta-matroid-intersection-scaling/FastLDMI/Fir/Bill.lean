import FastLDMI.Fir.Tariff

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fir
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

variable [DecidableEq K] {d₁ d₂ : Pulse (Vine.Roll V K)}

open Vine
variable {seed : Store V K} {job₀ job₁ : Pulse (Reply V K)}


theorem spend (w₀ : Plan kern K v M β R) (g : h ∈ E) (r₀ : r.length ≤ E.card)
    (D : Finset V) :
    Vine.total v r + 2000*(v.len+1) + 20 ≤ tariff β R * radius M E D := by
  obtain ⟨b,u,k⟩ := basic w₀ g D
  have p := w₀.base
  have q : 1 ≤ M^2 := one_le_pow₀ (by have := w₀.large;omega)
  have z := Nat.mul_le_mul (by omega : v.len+1 ≤ 2*M^2) r₀
  rw [mul_assoc 2] at z
  have t : 10000 ≤ tariff β R :=
    (by decide : 10000 ≤ 2000000000).trans
      ((Nat.le_mul_of_pos_right _ w₀.dense.pos).trans (standard w₀))
  apply le_trans _ (Nat.mul_le_mul t k)
  rw [Vine.total,mul_assoc 1000]
  omega

theorem sum {d : ℤ} {s₁ s₂ s₃ : ℕ}
    (w₀ : Plan kern K v M β R) (g : h ∈ E) (r₀ : r.length ≤ E.card)
    (a : s₁ ≤ River.rate β R*(M^2*E.card+t))
    (b : (s₂:ℤ)+(tariff β R:ℤ)*↑(t+p+z:ℕ)+(tariff β R:ℤ)*↑(80*radius M E D:ℕ) ≤
        ↑(Vine.total v r)+(tariff β R:ℤ)*d)
    (c : s₃ ≤ River.rate β R*(M^2*E.card+p+z))
    (e : u ≤ s₁ + s₂ + s₃ + 20) :
    (u:ℤ)+↑(2000*(v.len+1):ℕ) ≤ (tariff β R:ℤ)*d := by
  have h₁ := a.trans (Nat.mul_le_mul_right _ (large w₀))
  have h₂ := c.trans (Nat.mul_le_mul_right _ (large w₀))
  have h₃ := spend w₀ g r₀ D
  have h₄ := Nat.mul_le_mul_left (tariff β R) (basic w₀ g D).2.2
  rw [← Nat.cast_mul,← Nat.cast_mul,
    show tariff β R*(80*radius M E D) = 80*(tariff β R*radius M E D) by ring] at b
  rw [mul_add] at h₁
  rw [mul_add,mul_add] at h₂
  rw [mul_add (tariff β R) (t+p),mul_add (tariff β R) t] at b
  omega


end
end FastLDMI.Fir
