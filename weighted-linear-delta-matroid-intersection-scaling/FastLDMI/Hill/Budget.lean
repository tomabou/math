import FastLDMI.Hill.Cross

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Hill
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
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
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]

open Dell


def boost (β R : ℕ) := 4*Fir.tariff β R

def coeff (β R : ℕ) := 2000*Fir.tariff β R*(R+1)^2

def package (M : ℕ) (D : Finset V) := M^3*(M+D.card)

def charge (M R β : ℕ) (x : Store V K) :=
  boost β R * (Meter.value M (M^2) R univ x).toNat

theorem radius_le (b : Glen.Plan kern K v M β R) (D : Finset V) :
    radius M univ D ≤ package M D := by
  have e := (Glen.card_le v univ).trans b.base
  simp only [radius,univ_inter,package,mul_add]
  rw [show M^3*M = M^2*M^2 by ring]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e) le_rfl

theorem small (b : Glen.Plan kern K v M β R) (D : Finset V) :
    300*(v.len+1)^2 ≤ 1200*(Fir.tariff β R*package M D) := by
  have s : 1 ≤ M^2 := one_le_pow₀ (by have := b.large;omega)
  have g := b.base
  have r : (v.len+1)^2 ≤ 4*package M D := by
    refine (Nat.pow_le_pow_left (by omega : v.len+1 ≤ 2*M^2) 2).trans ?_
    rw [show (2*M^2)^2 = 4*(M^3*M) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have j : 1 ≤ Fir.tariff β R := by
    have := Fir.standard b
    have := b.dense.pos
    omega
  have := Nat.le_mul_of_pos_left (package M D) j
  omega

theorem fixed_cost (b : Glen.Plan kern K v M β R) (u : Billed M D x)
    (v₀ : Billed M D y) :
    300*(v.len+1)^2 + Fir.tariff β R*
      ((3*R+1)*(100*(R+1))*radius M univ D + reserve M D univ x + reserve M D univ y)
      ≤ coeff β R * package M D := by
  have p : 30*M^3*D.card ≤ 30*package M D := by
    rw [package,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  have e := u.trans p
  have f := v₀.trans p
  have w : 1200*package M D +
      ((3*R+1)*(100*(R+1))*radius M univ D + reserve M D univ x + reserve M D univ y)
      ≤ 2000*(R+1)^2*package M D := by
    have d := Nat.mul_le_mul_left ((3*R+1)*(100*(R+1))) (radius_le b D)
    have s := Nat.mul_le_mul_right (package M D)
      (show 1260+(3*R+1)*(100*(R+1)) ≤ 2000*(R+1)^2 by nlinarith)
    rw [add_mul] at s
    omega
  have z := Nat.mul_le_mul_left (Fir.tariff β R) w
  rw [mul_add _ (1200*package M D),mul_left_comm _ 1200,
    show Fir.tariff β R*(2000*(R+1)^2*package M D) = coeff β R*package M D by
      unfold coeff;ring] at z
  exact (Nat.add_le_add (small b D) le_rfl).trans z


end
end FastLDMI.Hill
