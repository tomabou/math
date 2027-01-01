import FastLDMI.Reduction
import FastLDMI.ReductionPrices

/-!
# Physical dimensions for the fully expanded integer problem

Dimension formulas are static affine expressions in the original public
and private sizes. Each scan is generated from the corresponding explicit
range, including those used to count and relabel the physical coordinates.
-/

namespace FastLDMI.Reduction.Physical
open LDMI Finset
open Padding Padding.Edit

set_option synthInstance.maxSize 1600
set_option maxHeartbeats 1600000

def labels (n x y : ℕ) := 52 * n + 50 * ((x+1)+(y+1)) + 5
def terms (n x y : ℕ) := 2 * labels n x y
def dim (n x y : ℕ) := 4 * labels n x y + 1

abbrev T (n x y : ℕ) := Fin (terms n x y)
abbrev I (n x y : ℕ) := Fin (labels n x y)
abbrev X (n x y : ℕ) (K : Type) := Mat (Axes (T n x y) (I n x y)) K
abbrev Costs (n x y : ℕ) := I n x y → ℤ
abbrev Bits (n x y : ℕ) := I n x y → Bool

theorem vertex_card (n x y : ℕ) : Fintype.card (Vtx n x y) = labels n x y :=
  position_count ..

theorem dim_eq (n x y : ℕ) :
    dim n x y = Fintype.card (Axes (T n x y) (I n x y)) + 1 := by
  simp only [Axes, T, I, Fintype.card_sum, Fintype.card_fin, terms, dim]
  omega

theorem dim_pos (n x y : ℕ) : 0 < dim n x y := Nat.zero_lt_succ _

theorem labels_le (n x y : ℕ) : labels n x y ≤ dim n x y := by unfold dim; omega

theorem dim_bound (n x y : ℕ) : dim n x y ≤ 421 * inputSize n x y := by
  unfold dim labels inputSize
  omega

theorem dim_lower (n x y : ℕ) : 2 * (inputSize n x y + 1) ≤ dim n x y := by
  unfold dim labels inputSize
  omega

theorem terminal_eq (n x y : ℕ) :
    terms n x y = 2 * labels n x y := rfl


def shape (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Shape (scale K ℚ n (x+1) (y+1)) (Vtx n x y) (terms n x y) (labels n x y) := by
  let m := scale K ℚ n (x+1) (y+1)
  let v := (grid K ℚ n (x+1) (y+1)).all
  let u := v.axis.sum v.axis
  let a : Extent m.dims (labels n x y) := ⟨⟨52,50,50,5⟩, by
    norm_num [m, scale, labels, Coefficients.eval]
    omega⟩
  let b : Extent m.dims (terms n x y) := ⟨⟨104,100,100,10⟩, by
    norm_num [m, scale, terms, labels, Coefficients.eval]
    omega⟩
  let p := Range.fin m (terms n x y) b
  let q := Range.fin m (labels n x y) a
  have vc := vertex_card n x y
  refine ⟨v, ⟨u, ⟨⟨104,100,100,10⟩,?_⟩,⟨v.formed,v.formed⟩⟩,
    ⟨v.axis.sum u, ⟨⟨156,150,150,15⟩,?_⟩,v.formed,v.formed,v.formed⟩,
    ⟨u.sum u, ⟨⟨208,200,200,20⟩,?_⟩,⟨v.formed,v.formed⟩,v.formed,v.formed⟩,
    p, q, ⟨p.axis.sum (q.axis.sum q.axis),⟨⟨208,200,200,20⟩,?_⟩,p.formed,q.formed,q.formed⟩,
    v.axis.length_eq.trans vc, ?_, firstPosition n (x+1) (y+1),
    fun Γ => (LDMI.Compile.firstSlot m n (x+1) (y+1) Γ).fit _ _⟩
  all_goals
    norm_num [Axis.length_eq,Fintype.card_sum,Fintype.card_fin,slots,scale,
      terms,labels,Coefficients.eval]
    omega

variable {n x y W : ℕ} {K : Type} [Field K] [DecidableEq K]

def matrix (P : Parity n x y K) : X n x y K :=
  let w := shape K n x y
  physical w.terms w.labels (rank w.vertex) (rank w.dual) P

def values (P : Parity n x y K) : I n x y → ℚ :=
  let w := shape K n x y
  costs w.labels (rank w.vertex) P

def decodeBits (P : Parity n x y K) (b : Bits n x y) : Selection n x y :=
  let w := shape K n x y
  Padding.recover w.labels (rank w.vertex) P (Shape.mask b)

/-- Numeric and structural guarantees at the input of the signed solver. -/
structure ValidInput (A : X n x y K) (c : Costs n x y) (W : ℕ) : Prop where
  alternating : Alt A
  all : Complete A univ
  zeroBlock : ∀ i j, A (.inr i) (.inr j) = 0
  bounded : ∀ i, (c i).natAbs ≤ W

theorem guaranteed {P : Parity n x y K} (h : Valid P W) :
    ∃ c : Costs n x y, (∀ i, values P i = (c i : ℚ)) ∧
      ValidInput (matrix P) c (1 + dim n x y * W) := by
  let w := shape K n x y
  obtain ⟨z, cast, small⟩ := integral_costs w.labels h.good (rank_inj w.vertex)
    h.integral (by rw [h.count]; omega)
  have size : P.f.real.card ≤ dim n x y := h.count.le.trans (dim_lower n x y)
  exact ⟨z, cast, alt_physical w.terms w.labels h.good, always w.terms w.labels h.good,
    fun _ _ => rfl, fun j => (small j).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _)⟩

theorem decoded {P : Parity n x y K} (h : Valid P W) {b : Bits n x y}
    (u : Optimal (matrix P) (values P) (Shape.mask b)) :
    P.Spec (decodeBits P b) := by
  let w := shape K n x y
  exact optimum w.terms w.labels h.good h.even (rank_inj w.vertex) (rank_inj w.dual) u

end FastLDMI.Reduction.Physical
