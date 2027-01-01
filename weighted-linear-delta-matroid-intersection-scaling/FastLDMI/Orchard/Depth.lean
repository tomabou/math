import FastLDMI.Amber.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Orchard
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


/-- A height allowance applies only to recursive cases. -/
def Fits (M level : ℕ) (D C : Finset V) :=
  M < C.card → (C ∩ D).Nonempty → 3^level * C.card ≤ 4^level

theorem Fits.start (M : ℕ) (D : Finset V) (h : C.card ≤ 2^R) : Fits M (3*R) D C := by
  intro _ _
  rw [pow_mul,pow_mul]
  exact (Nat.mul_le_mul_left _ h).trans (by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _)

theorem Fits.leaf (p : Fits M 0 D C) (h : 3 ≤ M)
    (g : (C ∩ D).Nonempty) : C.card ≤ M := by
  by_contra! b
  have : C.card ≤ 1 := by simpa using p b g
  omega

theorem Fits.side (u : 3^(level+1) * E.card ≤ 4^(level+1))
    (w : ¬ Large M E.card D C) : Fits M level D C := by
  intro k b
  have q : 4*C.card ≤ 3*E.card := le_of_not_gt fun a => w ⟨k,b,a⟩
  have d := Nat.mul_le_mul_left (3^level) q
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [show 4*(3^level*C.card) = 3^level*(4*C.card) by ring,
      show 4*4^level = 4^(level+1) by ring]
  exact d.trans (by rwa [← mul_assoc,← pow_succ])

abbrev Work (V K : Type) :=
  Finset V → V → (V → ℤ) → Twig V K → Ink V K → Pulse (Reply V K)

/-- Debit includes the recursion allowance and the change in potential. -/
def debit (M R level : ℕ) (D C : Finset V) (x y : Store V K) : ℤ :=
  ↑((level+1) * (100*(R+1)) * radius M C D) + Balance.net M R D C x y

def budget (M R level : ℕ) (D C : Finset V) (x : Store V K) (G : Finset V)
    (F : V → Store V K) :=
  ∑ i ∈ G, debit M R level D (part C x.m i) (Balance.old x i) (F i)

def Contract (v : Axis V) (M R level rate : ℕ) (P Q : Input V K)
    (D : Finset V) (w : Work V K) :=
  ∀ {C h q L τ X}, Old M R P Q D C h q L τ → Fits M level D C → On P C L X.1 →
    let u := w C h q τ X
    Finished v M D P Q C h q L τ X u.val ∧
    (u.time:ℤ) + ↑(1000*(v.len+1)) ≤ (rate:ℤ)*debit M R level D C (tree h q τ) u.val.1

theorem add (i₀ : i ∉ G) (M R level : ℕ) (D C : Finset V)
    (x : Store V K) (F : V → Store V K) (y : Store V K) :
    budget M R level D C x (insert i G) (Function.update F i y) =
      debit M R level D (part C x.m i) (Balance.old x i) y + budget M R level D C x G F := by
  rw [budget,sum_insert i₀,Function.update_self]
  congr 1
  exact sum_congr rfl fun j a => by
    rw [Function.update_of_ne (show j ≠ i from fun k => i₀ (k ▸ a))]


end
end FastLDMI.Orchard
