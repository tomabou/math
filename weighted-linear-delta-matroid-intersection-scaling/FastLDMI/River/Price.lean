import FastLDMI.River.Run

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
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
variable [DecidableEq K]

variable {r r' : Page V K} {rs rs' rs₀ : List (Page V K)} {p₀ p₁ p₂ p₃ : ℕ} {z₀ z₁ z₂ : ℕ}
open Current


def cost (M β R n b p z : ℕ) := (n+1)*100*stepFee β R (M^2*b+p+z)

theorem cost_split {b c : ℕ} :
    cost M β R (n+1) (b+c) (p₁+p₂) (z₁+z₂) =
    cost M β R n b p₁ z₁ + cost M β R n c p₂ z₂ +
      cost M β R 0 (b+c) (p₁+p₂) (z₁+z₂) := by
  unfold cost stepFee
  ring

variable (w₀ : Current.Layout T K v v E M a (M^2) β R)
include w₀

theorem light {b : ℕ} (d : 0 < b) (p z : ℕ) :
    100+20*b+12*(R*M) + 100000*p ≤ stepFee β R (M^2*b+p+z) := by
  have g : b ≤ M^2*b := Nat.le_mul_of_pos_left _ w₀.square
  have s : M ≤ M^2*b := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ d)
  have h : R ≤ Current.price β R := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.mul_pos (by decide) w₀.fuel.pos) (by have := w₀.log;omega))
  have l := Nat.mul_le_mul h s
  have t := Nat.mul_le_mul_left (Current.price β R) g
  have w := Nat.mul_le_mul_right (M^2*b+p+z) w₀.multiplier
  unfold stepFee
  linarith only [l,g,d,w,Nat.zero_le p,Nat.zero_le z,Nat.zero_le (Current.price β R*p),
    Nat.zero_le (Current.price β R*z)]

theorem base_cost {b : ℕ} (d : 0 < b) (n p z : ℕ) :
    16+100000*p ≤ cost M β R n b p z := by
  have v := light w₀ d p z
  have g := Nat.le_mul_of_pos_left (100*stepFee β R (M^2*b+p+z)) (Nat.succ_pos n)
  rw [cost,Nat.mul_assoc];exact le_trans (by omega) g

theorem inc_cost {b c : ℕ} (d : 0 < b) (w : k ≤ b+c) (h : u ≤ R*M) (n p q z t : ℕ) :
    100+20*k+u*12 + 10*stepFee β R (M^2*(c+1)+z) +
      cost M β R n b p z + cost M β R n c q t ≤ cost M β R (n+1) (b+c) (p+q) (z+t) := by
  have v := light w₀ (show 0 < b+c by omega) (p+q) (z+t)
  have g : stepFee β R (M^2*(c+1)+z) ≤ stepFee β R (M^2*(b+c)+(p+q)+(z+t)) :=
    Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (M^2) (show c+1 ≤ b+c by omega);omega)
  rw [cost_split]
  unfold cost
  omega


end
end FastLDMI.River
