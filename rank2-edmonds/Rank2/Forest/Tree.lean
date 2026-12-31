import Rank2.Forest.Directions
import Rank2.Forest.Mask

/-! Rooted tree propagation. Each edge is certified by two directional
determinants. The recursion evaluates precisely the ratios in (14). -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

structure Tree {m : ℕ} (B : Support m) where
  root : Fin m
  parent : Fin m → Fin m
  depth : Fin m → ℕ
  mem : B root = true
  rooted : parent root = root
  base : depth root = 0
  stays : ∀ i, B i = true → B (parent i) = true
  up : ∀ i, B i = true → i ≠ root → depth i = depth (parent i) + 1

variable {m : ℕ} {K H : Type} [Field K] {s B : Support m} {i j : Fin m}
    {a : Left m K} {C : Mid m K} {b : Right m K} {R : H → Right m K}

namespace Tree
variable (T : Tree B)

def Linked (C : Mid m K) (R : H → Right m K) : Prop :=
  ∀ i, B i = true → i ≠ T.root → Arc C R (T.parent i) i

def Oriented (C : Mid m K) (b : Right m K) : Prop :=
  ∀ i, B i = true → i ≠ T.root →
    orient C b (T.parent i) i ≠ 0 ∧ orient C b i (T.parent i) ≠ 0

theorem descend {P : Fin m → Prop} (hroot : P T.root)
    (step : ∀ i, B i = true → i ≠ T.root → P (T.parent i) → P i)
    (i : Fin m) (hi : B i = true) : P i := by
  suffices ∀ n : ℕ, ∀ i, B i = true → T.depth i = n → P i from this _ _ hi rfl
  intro n
  induction n with
  | zero =>
    intro i hi e
    by_cases h : i = T.root
    · rwa [h]
    · have := T.up i hi h
      omega
  | succ n ih =>
    intro i hi e
    by_cases h : i = T.root
    · rwa [h]
    · have := T.up i hi h
      exact step i hi h (ih _ (T.stays i hi) (by omega))

theorem ascend {P : Fin m → Prop}
    (step : ∀ i, B i = true → i ≠ T.root → P i → P (T.parent i))
    (i : Fin m) (hi : B i = true) (h : P i) : P T.root :=
  T.descend (P := fun j => P j → P T.root) id
    (fun j hj hn ih e => ih (step j hj hn e)) i hi h

theorem changes {Y : Type} (u : Fin m → Y) (h : u i ≠ u T.root)
    (hi : B i = true) :
    ∃ j, B j = true ∧ j ≠ T.root ∧ u j ≠ u (T.parent j) := by
  by_contra! hn
  exact h (T.descend (P := fun j => u j = u T.root) rfl
    (fun j hj hne ih => (hn j hj hne).trans ih) i hi)

/-- The denominator is the orientation facing the parent. -/
def ratio (C : Mid m K) (b : Right m K) (i : Fin m) :=
  -orient C b (T.parent i) i / orient C b i (T.parent i)

def product (C : Mid m K) (b : Right m K) : ℕ → Fin m → K
  | 0, _ => 1
  | n+1,i => product C b n (T.parent i) * T.ratio C b i

def weight (C : Mid m K) (b : Right m K) (i : Fin m) :=
  T.product C b (T.depth i) i

def predicted (C : Mid m K) (b : Right m K) : Left m K :=
  Matrix.of fun u q => if B q.1 then T.weight C b q.1 * perp (col b q.1) u q.2 else 0

@[simp] theorem weight_root (C : Mid m K) (b : Right m K) :
    T.weight C b T.root = 1 := by rw [weight,T.base,product]

theorem weight_step (C : Mid m K) (b : Right m K) (hi : B i = true)
    (hn : i ≠ T.root) :
    T.weight C b i = T.weight C b (T.parent i) * T.ratio C b i := by
  rw [weight,T.up i hi hn,product,weight]

theorem weight_ne (h : T.Oriented C b) (i : Fin m) (hi : B i = true) :
    T.weight C b i ≠ 0 := by
  refine T.descend (P := fun j => T.weight C b j ≠ 0) (by simp) ?_ _ hi
  intro j hj hn ih
  rw [T.weight_step C b hj hn,ratio]
  exact mul_ne_zero ih (div_ne_zero (neg_ne_zero.mpr (h j hj hn).1) (h j hj hn).2)

theorem predicted_row (C : Mid m K) (b : Right m K) (hi : B i = true) :
    row (T.predicted C b) i = T.weight C b i • perp (col b i) := by
  ext u l
  simp [predicted,hi]

theorem predicted_support (C : Mid m K) (b : Right m K) :
    T.predicted C b * mask B K = T.predicted C b := by
  ext u q
  rw [mul_mask]
  cases h : B q.1 <;> simp [predicted,h]

theorem active (h : T.Oriented C b) (hl : Live B b) : Active (T.predicted C b) b B := by
  intro i hi
  rw [T.predicted_row C b hi]
  exact ⟨smul_ne_zero (T.weight_ne h i hi) (perp_ne (hl i hi)),hl i hi⟩

theorem predicted_edge (h : T.Oriented C b) (hi : B i = true) (hn : i ≠ T.root) :
    mixed (T.predicted C b) C b (T.parent i) i = 0 := by
  rw [mixed,hit_scale (T.predicted_row _ _ (T.stays i hi)),hit_scale (T.predicted_row _ _ hi),
    T.weight_step _ _ hi hn,ratio,mul_assoc,div_mul_cancel₀ _ (h i hi hn).2,mul_neg,
    add_neg_cancel]

end Tree
end Rank2.Forest
