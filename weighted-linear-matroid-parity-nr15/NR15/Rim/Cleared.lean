import NR15.Rim.Reach

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}

open Matrix
variable {a₀ a₁ : Deck F n} {L : List (Stroke F n)}
  {G : Matrix (Fin n) (Fin n) F} {w : Glass F}


def marks (p : Scale) (u : ℕ) (a₀ a₁ : Deck F n) (L : List (Stroke F n)) :=
  amount u (width a₀ a₁ L) + amount u (small p a₁ (width a₁ a₀ (reverse L)))

def bill (δ : ℝ) (n u b t H N D V : ℕ) :=
  (loopBill n t : ℝ) + loose u b t V + Shear.shortPrice δ u b t H N 4 D

structure Cleared (δ : ℝ) (v : Job F) (N D : ℕ) (B : ℝ) : Prop where
  lead : (loopBill v.2.1.2.1.1 v.1.2.1:ℝ) ≤ B
  down : (allot false (left v).2.1 v.1.1.1 v.1.1.2 v.1.2.1:ℝ) ≤ B
  up : (allot true (right v).2.1 v.1.1.1 v.1.1.2 v.1.2.1:ℝ) ≤ B
  draw : Shear.Fits (Mouth.draw (canvas v)) N 4 D
  time : Shear.shortPrice δ v.1.1.1 v.1.1.2 v.1.2.1 v.1.2.2 N 4 D ≤ B

theorem Passage.cleared (y : Passage p a₀ a₁ χ π L G z w f u b t H N D)
    (δ : ℝ) (A : Grid F) :
    Cleared δ (task p z w f A u b t H) N D
      (bill δ n u b t H N D (marks p u a₀ a₁ L)) := by
  obtain ⟨h,e⟩ := y.view
  let v := task p z w f A u b t H
  have l := e.marks y.price y.pos y.rows y.shade (lifted (right v)) b H
  have t₀ : 0 ≤ Shear.shortPrice δ u b t H N 4 D := by unfold Shear.shortPrice; positivity
  have s₁ : (loopBill n t:ℝ) ≤ bill δ n u b t H N D (marks p u a₀ a₁ L) := by
    unfold bill;exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right t₀)
  have s₂ : (loose u b t (marks p u a₀ a₁ L):ℝ) ≤
      bill δ n u b t H N D (marks p u a₀ a₁ L) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right t₀)
  refine ⟨?_,?_,?_,l.fits (y.depth h e.chief) y.slab y.fits y.window y.horizontal y.vertical,?_⟩
  · change (loopBill w.1.1 t:ℝ) ≤ _
    rwa [y.upper.size]
  · refine le_trans (Nat.cast_le.mpr ?_) s₂
    change allot false (z,0,0) u b t ≤ _
    rw [down_fee (s:=(z,0,0)) y.lower y.rows.1 y.span b]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _
  · refine le_trans (Nat.cast_le.mpr ?_) s₂
    change allot true (w,lead p w t) u b t ≤ _
    rw [up_fee e y.rows.1 b]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) _
  exact le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))


end NR15.Rim
