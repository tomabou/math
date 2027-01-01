import FastLDMI.Window.Beacon
import LDMI.Hole

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Matrix V V K} {H : (V → K) → Prop} {S U : Finset V}
  {c f g b u v : V → K} {x y : K}

def house (A : Matrix V V K) (f g : V → K) : Mat (Bool ⊕ V) K
  | inl _,inl _ => 0
  | inl i,inr j => target f g i j
  | inr i,inl j => -target f g j i
  | inr i,inr j => -A i j

def crop (S : Finset V) : Finset (Bool ⊕ V) := univ.disjSum S

omit [Fintype V] [DecidableEq V] in
theorem house_alt (a : Alt A) (f g : V → K) : Alt (house A f g) := by
  constructor
  · rintro (i|i) <;> simp [house,a.diag]
  rintro (i|i) (j|j) <;> simp [house]
  rw [a.skew]; simp

variable {w : Bool ⊕ V → K}
omit [DecidableEq V] in
theorem row_eval (A : Matrix V V K) (f g : V → K) (w : Bool ⊕ V → K) (i : Bool) :
    mv (house A f g) w (inl i) = target f g i ⬝ᵥ (w ∘ inr) := by
  simp [mv,Fintype.sum_sum_type,house,dotProduct]

omit [DecidableEq V] in
theorem col_eval (A : Matrix V V K) (f g : V → K) (w : Bool ⊕ V → K) (i : V) :
    mv (house A f g) w (inr i) =
      - ((A *ᵥ (w ∘ inr)) i + w (inl false) * f i + w (inl true) * g i) := by
  simp only [mv,Fintype.sum_sum_type,Fintype.sum_bool,house,target,if_true,
    Bool.false_eq_true,if_false,neg_mul,sum_neg_distrib,mulVec,dotProduct,Function.comp_apply]
  ring

omit [Fintype V] [DecidableEq V] in
theorem crop_supp : Supp (crop S) w ↔ Supp S (w ∘ inr) := by
  constructor
  · intro h i n; exact h _ (by simp [crop,n])
  intro h i n; cases i with
  | inl i => simp [crop] at n
  | inr i => exact h i (by simpa [crop] using n)

omit [DecidableEq V] in
theorem mul_eval (e : ∀ i ∈ S, mv (house A f g) w (inr i) = 0)
    (p : Supp S u) :
    u ⬝ᵥ A *ᵥ (w ∘ inr) + w (inl false) * (f ⬝ᵥ u) + w (inl true) * (g ⬝ᵥ u) = 0 := by
  rw [dotProduct,dotProduct,dotProduct,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_eq_zero; intro i _
  by_cases q : i ∈ S
  · have k := e _ q
    rw [col_eval,neg_eq_zero] at k
    linear_combination u i * k
  simp [p _ q]

omit [Fintype V] in
theorem basis_supp {i : V} (p : i ∈ S) : Supp S (unitVec K i) := by
  intro j h
  rw [delta,if_neg (fun e : i = j => h (e ▸ p))]

end
end FastLDMI.Gliding
