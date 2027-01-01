import FastLDMI.Tier.WeakPrice.Context

/-! # Extending real partitions, prices and matrices over synthetic coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}


def Clean (σ g : V → V) :=
  (∀ i, σ i = i → g i = i) ∧ ∀ i, σ i = i → ∀ j, g j = g i → j = i

theorem clean_cache (v : Cache P Y All x L) : Clean P.mate x.m :=
  ⟨fun _ t => v.single trivial t,fun _ t _ h => v.isolated trivial t trivial h⟩

theorem seats_merge (σ : V → V) (b : Merges g k) (i : V) :
    Merges (seats σ g (g i)) (seats σ k (k i)) := by
  intro j l v
  unfold seats at *
  split_ifs at v ⊢ <;> exact b v

theorem attach_merge (s : Clean σ g) (a : σ i = i) (h : V) :
    Merges (seats σ g i) (seats σ g (g h)) := by
  intro j l v
  by_cases r : σ j = j
  · rw [seats,if_pos r] at v ⊢
    by_cases t : σ l = l
    · rw [seats,if_pos t]
    rw [seats,if_neg t,←s.1 i a] at v
    exact (t (by rw [s.2 i a _ v.symm,a])).elim
  rw [seats,if_neg r] at v ⊢
  by_cases t : σ l = l
  · rw [seats,if_pos t,←s.1 i a] at v
    exact (r (by rw [s.2 i a _ v,a])).elim
  rw [seats,if_neg t] at v ⊢
  exact v

theorem fixed_mul (a : Stationary σ A) (b : Stationary σ B) :
    Stationary σ (A*B) := by
  constructor
  · intro i e j
    simp [Matrix.mul_apply,a.row i e,one_apply,b.row _ e]
  intro i e j
  simp [Matrix.mul_apply,b.col i e,one_apply,a.col _ e]

theorem fixed_one (σ : V → V) : Stationary σ (1 : Matrix V V K) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem seat_aligned (a : Aligned g A) (b : Stationary σ A) (h : V) :
    Aligned (seats σ g h) A := by
  intro i j n
  by_cases e : i = j
  · rw [e]
  have r : σ i ≠ i := fun y => n (by rw [b.row _ y,one_apply,if_neg e])
  have t : σ j ≠ j := fun y => n (by rw [b.col _ y,one_apply,if_neg e])
  rw [seats,if_neg r,seats,if_neg t,a n]

theorem seat_filter (a : Respects q q A) (b : Stationary σ A) (p : V → ℤ) :
    Respects (setPrice σ q p) (setPrice σ q p) A := by
  intro i j n
  by_cases e : i = j
  · rw [e]
  have r : σ i ≠ i := fun y => n (by rw [b.row _ y,one_apply,if_neg e])
  have t : σ j ≠ j := fun y => n (by rw [b.col _ y,one_apply,if_neg e])
  rw [setPrice,if_neg r,setPrice,if_neg t]
  exact a n

theorem seat_link (a : Alt X) (b : Blank σ X) (h : Aligned g X)
    (f : Respects (-q) q X) (p : V → ℤ) (i : V) :
    Aligned (seats σ g i) X ∧ Respects (-(setPrice σ q p)) (setPrice σ q p) X := by
  constructor
  · intro j l n
    have v : σ j ≠ j := fun h => n (b _ h _)
    have u : σ l ≠ l := fun h => n (b.zero a h _)
    rw [seats,if_neg v,seats,if_neg u,h n]
  intro j l n
  have v : σ j ≠ j := fun h => n (b _ h _)
  have u : σ l ≠ l := fun h => n (b.zero a h _)
  rw [Pi.neg_apply,setPrice,if_neg v,setPrice,if_neg u]
  exact f n

end
end FastLDMI.Tier.WeakPrice
