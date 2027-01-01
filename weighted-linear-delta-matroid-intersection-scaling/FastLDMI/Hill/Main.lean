import FastLDMI.Hill.Budget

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


theorem paid (b : Glen.Plan kern K v M β R) (a : Billed M D x) (u : Billed M D y)
    (h : (n:ℤ) ≤ ↑(300*(v.len+1)^2:ℕ) +
     (Fir.tariff β R:ℤ)*debit M R (3*R) D univ x y) :
    n + charge M R β y ≤ charge M R β x + coeff β R*package M D := by
  have q : (charge M R β x:ℤ) =
      (4:ℤ)*↑(Fir.tariff β R)*Meter.value M (M^2) R univ x := by
    rw [charge,boost,Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (Meter.value_nonneg ..)]
    rfl
  have p : (charge M R β y:ℤ) =
      (4:ℤ)*↑(Fir.tariff β R)*Meter.value M (M^2) R univ y := by
    rw [charge,boost,Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (Meter.value_nonneg ..)]
    rfl
  have c := Int.ofNat_le.mpr (fixed_cost b a u)
  rw [← Int.ofNat_le,Nat.cast_add,p,Nat.cast_add,q,Nat.cast_mul]
  simp only [Nat.cast_add,Nat.cast_mul] at c
  unfold debit Balance.net at h
  simp only [Nat.cast_add,Nat.cast_mul] at h
  linarith only [c,h]

theorem finish (b : Glen.Plan kern K v M β R) (g : Whole M R P Q D x L)
    (a : A = Table.inBasis L (-P.mat)) (v₀ : Billed M D x)
    (u : ∀ {y N}, Converted M D P Q x y L N → Billed M D y) :
    let p := Dell.run kern v M R D P.mate P.pay Q.pay x A
    ∃ N, Converted M D P Q x p.val.1 L N ∧ p.val.2 = Table.inBasis N (-Q.mat) ∧
      p.time + charge M R β p.val.1 ≤ charge M R β x + coeff β R*package M D := by
  obtain ⟨N,k,h,e⟩ := Dell.run_ok b g a
  exact ⟨N,k,h,paid b v₀ (u k) e⟩


end
end FastLDMI.Hill
