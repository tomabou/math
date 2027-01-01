import FastLDMI.Water.Sum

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


def excess (E D : Finset V) : ℤ := (E.card:ℤ)*↑(4*(E ∩ D).card : ℕ)

def gap (M : ℕ) (D E C : Finset V) (μ : V → V) (j : V) (x y : Store V K) (l : ℤ) : ℤ :=
  (2*((M^2:ℕ):ℤ)+1)*l + ↑(C.card^2 : ℕ) - ↑(pairs y.m C) +
    (share M E.card:ℤ)*(splitFee μ j C x y 0 + excess E D)

def amount (M R level : ℕ) (D E C : Finset V) (μ : V → V) (j : V)
    (x y : Store V K) (l : ℤ) :=
  debit M R level D C x y + gap M D E C μ j x y l

theorem widening (v₀ : Keep J C x₀ x) (w : Keep J C x₁ y) (s : J ⊆ C) (g : j ∈ J)
    (M : ℕ) (D E : Finset V) (μ : V → V) (l : ℤ) :
    gap M D E J μ j x₀ x₁ l ≤ gap M D E C μ j x y l := by
  have z := Balance.more_pairs s w
  unfold gap
  rw [Balance.split_piece v₀ w s g]
  omega

theorem within (w : Old M R P Q D C h q L τ) (u : C ⊆ E) :
    extra P Q C ≤ ↑(4*(E ∩ D).card : ℕ) :=
  w.scope.limit.trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left _
    (card_le_card (inter_subset_inter u Subset.rfl))))

theorem first_gap (w : Frame M R P Q D E C h q L l f x B)
    (s : Children n P Q C x B S Y₂) (g : j ∈ C) :
    0 ≤ gap M D E C Q.mate j x (Small.start C x S) 0 := by
  have a := (abs_le.mp (Balance.split_start s g (card_le_card w.sub)
    (within w.toOld w.sub))).1
  have b : 0 ≤ splitFee Q.mate j C x (Small.start C x S) 0 + excess E D :=
    neg_le_iff_add_nonneg.mp a
  have c := Balance.pairs_le (Small.start C x S).m C
  unfold gap
  apply add_nonneg _ (mul_nonneg (Int.natCast_nonneg _) b)
  rw [mul_zero,zero_add]
  exact sub_nonneg.mpr (Int.ofNat_le.mpr c)

theorem final_gap (w : Old M R P Q D E h q L τ)
    (u : Fixed M D P Q E h q L τ y N H) (g : j ∈ E) :
    splitFee Q.mate j E (tree h q τ) y 0 ≤ excess E D := by
  let e := Span.subtype (inside E)
  have b : Repaired _ _ P Q (tree h q τ) y L N := ⟨w.scope.forest,u.solved.forest,u.solved.above e⟩
  exact (abs_le.mp (Balance.split_bound b w.scope.raise e g le_rfl w.scope.limit)).2


end
end FastLDMI.Water
