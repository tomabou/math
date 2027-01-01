import FastLDMI.Glen.Still

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Glen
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




open Small.Code
def localBill (v : Axis V) (M β : ℕ) (C D : Finset V) :=
  20*(v.len+1)+1+(50*(v.len+1)+1+(2+(bill v C (4*(C ∩ D).card)+1+
  (paintFee v C (255000*External.unit 4 β (M^2) C (C ∩ D))+1+6))))

theorem Plan.basic (w : Plan kern K v M β R) (p : h ∈ C) (D : Finset V) :
    M^2*C.card ≤ β*radius M C D ∧ M^2 ≤ β*radius M C D ∧
      v.len + 1 ≤ 2*(β*radius M C D) := by
  have e := w.dense.pos
  have b := w.base
  have z : 1 ≤ M^2 := one_le_pow₀ (by have := w.large;omega)
  have a : M^2*C.card ≤ β*radius M C D :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ e)
  have c : M^2 ≤ β*radius M C D :=
    (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨h,p⟩)).trans a
  exact ⟨a,c,by omega⟩

theorem max_cost (w : Plan kern K v M β R) (b : C.card ≤ M)
    (p : h ∈ C) (t : (C ∩ D).Nonempty) :
    localBill v M β C D ≤ 1000000000 * (β * radius M C D) := by
  have t₁ : 1 ≤ M := by have := w.large;omega
  have r : (M+1)^2 ≤ 4*(M^2) := by nlinarith
  let k := (C ∩ D).card
  let A := β * radius M C D
  have u := local_bound v w.base r (Nat.lt_succ_of_le b) p t 4
  have c : M^2*C.card ≤ M^3 := by rw [pow_succ M 2];exact Nat.mul_le_mul_left _ b
  have e : β*(M^3*k) ≤ A := Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  have f : (M^2*C.card+C.card^3)*k ≤ 2*A := by
    rw [two_mul,add_mul]
    have h₁ : M^3*k ≤ A := (Nat.le_mul_of_pos_left _ w.dense.pos).trans e
    exact Nat.add_le_add ((Nat.mul_le_mul_right k c).trans h₁)
      ((Nat.mul_le_mul_right k (Nat.pow_le_pow_left b 3)).trans h₁)
  have g : External.unit 4 β (M^2) C (C ∩ D) ≤ 5*A := by
    rw [External.unit,show (4+1)*β*M^2*C.card*(C ∩ D).card = 5*(β*((M^2*C.card)*k)) by
      dsimp [k];ring]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left β (Nat.mul_le_mul_right k c)).trans e)
  have q := paint_bound (C:=C) w.base t₁ (255000*External.unit 4 β (M^2) C (C ∩ D))
  obtain ⟨z₀,z₁,z₂⟩ := w.basic p D
  rw [show 20000000*(4+1)*(M^2*C.card+C.card^3)*(C ∩ D).card =
    100000000*((M^2*C.card+C.card^3)*k) by dsimp [k];ring] at u
  rw [show 640*M^2*(C.card+1) = 640*(M^2*C.card+M^2) by ring] at q
  unfold localBill
  omega


end
end FastLDMI.Glen
