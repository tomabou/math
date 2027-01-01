import FastLDMI.Water.Pay

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Water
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


open Orchard Hunt.Code
variable {c₀ c₁ : ℕ} {Z₄ : V → Matrix V V K}


theorem span_cap (w : Plan kern K v M β R) (m : M ≤ E.card)
    (g : l ≤ ↑(R*M : ℕ)) :
    (2*((M^2:ℕ):ℤ)+1)*l + ↑(E.card^2:ℕ) ≤
    ↑((3*R+1)*(M^2*E.card):ℕ) := by
  have t : 1 ≤ M^2 := one_le_pow₀ (by have := w.large;omega)
  have k : E.card ≤ M^2 := (card_le v E).trans w.base
  have c : E.card^2 ≤ M^2*E.card := by rw [sq];exact Nat.mul_le_mul_right _ k
  have p : (2*M^2+1)*(R*M) ≤ 3*R*(M^2*E.card) := by
    refine (Nat.mul_le_mul (by omega : 2*M^2+1 ≤ 3*M^2) (Nat.mul_le_mul_left R m)).trans ?_
    exact le_of_eq (by ring)
  have a := mul_le_mul_of_nonneg_left g
    (show 0 ≤ 2*((M^2:ℕ):ℤ)+1 by positivity)
  have d : (2*M^2+1)*(R*M)+E.card^2 ≤ (3*R+1)*(M^2*E.card) := by
    rw [add_mul (3*R),one_mul]
    exact Nat.add_le_add p c
  exact (add_le_add a (le_refl (↑(E.card^2:ℕ):ℤ))).trans (by exact_mod_cast d)

theorem cut_cap (s : E.card ≤ M^3)
    (k : l ≤ excess E D) :
    (share M E.card:ℤ)*(l + excess E D) ≤ ↑(16 * (M^3*(E ∩ D).card):ℕ) := by
  apply (mul_le_mul_of_nonneg_left (add_le_add_left k _)
    (Int.natCast_nonneg (share M E.card))).trans
  have p := Nat.mul_le_mul_right (8*(E ∩ D).card) (share_cap s)
  unfold excess
  push_cast
  calc
    _ = ((E.card:ℤ) * ↑(share M E.card)) * (8 * ↑(E ∩ D).card) := by ring
    _ ≤ (2*(M:ℤ)^3)*(8*↑(E ∩ D).card) := by exact_mod_cast p
    _ = _ := by ring

theorem enough (w : Plan kern K v M β R) (m : M ≤ E.card)
    (b : Old M R P Q D E h q L τ) (g : j ∈ E)
    (s : Fixed M D P Q E h q L τ y N H) (k : l ≤ ↑(R*M:ℕ)) (level : ℕ) :
    amount M R level D E E Q.mate j (tree h q τ) y l + ↑(80*radius M E D:ℕ) ≤
      debit M R (level+1) D E (tree h q τ) y := by
  have u := span_cap w m k
  have z := cut_cap (w.layout m).cube (final_gap b s g)
  have e : (3*R+1)*(M^2*E.card)+16*(M^3*(E ∩ D).card) ≤
      20*(R+1)*radius M E D := by
    unfold radius
    rw [mul_add (20*(R+1))]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have d := Nat.mul_le_mul_right (radius M E D) (by omega : 20*(R+1)+80 ≤ 100*(R+1))
  rw [add_mul] at d
  unfold amount gap debit
  rw [show (level+1+1)*(100*(R+1))*radius M E D =
    (level+1)*(100*(R+1))*radius M E D + 100*(R+1)*radius M E D by ring]
  omega


end
end FastLDMI.Water
