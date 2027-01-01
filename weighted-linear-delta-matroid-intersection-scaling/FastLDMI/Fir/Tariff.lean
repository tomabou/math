import FastLDMI.Vine.Main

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


def tariff (β R : ℕ) := 200000 * River.rate β R

theorem large (w : Plan kern K v M β R) : River.rate β R ≤ tariff β R :=
  Nat.le_mul_of_pos_left _ (by decide)

theorem standard (w : Plan kern K v M β R) : 2000000000 * β ≤ tariff β R := by
  have h : 10000 * β ≤ River.rate β R :=
    (Amber.rate_le w.dense.pos w.log).trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.succ_pos _) (by decide)))
  rw [tariff,show 2000000000 = 200000*10000 by decide, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem len (w : Plan kern K v M β R) (E : Finset V) : E.card ≤ 2^R :=
  (Glen.card_le v E).trans (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) w.bits))

theorem basic (w : Plan kern K v M β R) (g : h ∈ E) (D : Finset V) :
    1 ≤ M^2*E.card ∧ v.len+1 ≤ 2*(M^2*E.card) ∧ M^2*E.card ≤ radius M E D := by
  have a : 1 ≤ M^2 := one_le_pow₀ (by have := w.large;omega)
  have b := Nat.le_mul_of_pos_right (M^2) (card_pos.mpr ⟨h,g⟩)
  exact ⟨a.trans b,by have := w.base;omega,Nat.le_add_right ..⟩

def Paid (v : Axis V) (M R level β : ℕ) (P Q : Input V K)
    (D C : Finset V) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (τ : Twig V K) (X : Ink V K) (u : Pulse (Reply V K)) :=
  Finished v M D P Q C h q L τ X u.val ∧
    (u.time:ℤ) + ↑(2000*(v.len+1):ℕ) ≤
      (tariff β R:ℤ)*debit M R level D C (tree h q τ) u.val.1

theorem cheap (w : Plan kern K v M β R) (g : h ∈ C)
    (d : job₀.Ensures (Finished v M D P Q C h q L τ X₀)
      (1000000000*(β*radius M C D))) (level : ℕ) :
    Paid v M R level β P Q D C h q L τ X₀ job₀ := by
  refine ⟨d.1,?_⟩
  have u := d.1.funded R D
  have y := (w.basic g D).2.2
  have m := Nat.mul_le_mul_right (radius M C D) (standard w)
  rw [mul_assoc] at m
  have t : radius M C D ≤ (level+1) * (100*(R+1))*radius M C D :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have c : (radius M C D:ℤ) ≤ debit M R level D C (tree h q τ) job₀.val.1 :=
    (Int.ofNat_le.mpr t).trans (le_add_of_nonneg_right u)
  apply le_trans _ (mul_le_mul_of_nonneg_left c (Int.natCast_nonneg _))
  exact_mod_cast (show job₀.time + 2000*(v.len+1) ≤ tariff β R*radius M C D from
    by have := d.2;omega)


end
end FastLDMI.Fir
