import FastLDMI.Orchard.Main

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


theorem indicator_sum (C D : Finset V) :
    (C ∩ D).card = ∑ i ∈ C, if i ∈ D then 1 else (0:ℕ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1

theorem radii (b : Balance.Parts C μ x F) (D : Finset V) (M : ℕ) :
    (∑ i ∈ sons C μ, radius M (part C μ i) D) = radius M C D := by
  have z := b.total (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at z
  simp only [radius,sum_add_distrib,← mul_sum,z,indicator_sum,b.total]

theorem sum_debit (b : Balance.Parts C μ x F) (g : Balance.Parts C μ y F₁)
    (M R level : ℕ) (D : Finset V) :
    (∑ i ∈ sons C μ, debit M R level D (part C μ i) (F i) (F₁ i)) =
      debit M R level D C x y := by
  simp only [debit,sum_add_distrib,← Nat.cast_sum,← mul_sum,radii b,Balance.sum_net b g]

theorem sum_budget
    (s : Children (Fintype.card V+1) P Q C x B (answers F Z₂) Y₂)
    (D : Finset V) (M R level : ℕ) :
    budget M R level D C x (sons C x.m) F =
      debit M R level D C x (Small.start C x (answers F Z₂)) :=
  sum_debit (Balance.before s.old.toSurface) (Balance.after s) M R level D

theorem join_budget (g : i ∈ sons C x.m)
    (s : Children (Fintype.card V+1) P Q C x B (answers (Function.update F i x₀) Z₂) Y₂)
    (D : Finset V) (M R level : ℕ) :
    budget M R level D C x (siblings C x.m (some i)) F +
       debit M R level D (part C x.m i) (Balance.old x i) x₀ =
      debit M R level D C x (Small.start C x (answers (Function.update F i x₀) Z₂)) := by
  rw [← sum_budget s,add_comm,← Orchard.add (by simp [siblings]),siblings,insert_erase g]


end
end FastLDMI.Water
