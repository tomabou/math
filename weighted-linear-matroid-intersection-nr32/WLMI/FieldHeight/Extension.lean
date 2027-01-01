import WLMI.FieldHeight.Scalars
import WLMI.Height.TotalStart
import WLMI.Height.Sampling

/-! # Algebraic representations through a change of scalar field

An expression gauge on input entries extends to the actual array
representation of every rational ticket. Decoding uses the multiplication
matrix of the common denominator. This step is uniform over all entries
of the table, even if its elements were obtained by unrelated pivots.
-/
noncomputable section
namespace WLMI.FieldHeight
open Scalar Height WLMI.Uniform Matrix Finset
variable {d a b l : ℕ} {c : Uniform.Ticket d} {E I J : Type}
  [Field E] [Algebra ℚ E] {S : ℚ → Prop}

def Coordinates (S : ℚ → Prop) (g : Generator ℚ E c) (b : ℕ) (x : FieldVec g.b) :=
  ∀ i, Expression S b (load x i)

def stepCost (d : ℕ) := d*(coeffCost d+d)

variable {g : Generator ℚ E c} {x y : FieldVec g.b}

theorem Coordinates.action (hx : Coordinates S g b x) (i j : Fin d) :
    Expression S (b+stepCost d) (Scalar.action x i j) := by
  rw [← g.action_eq]
  exact act_bound (companion S c) hx i j

theorem Coordinates.times (hx : Coordinates S g a x) (hy : Coordinates S g b y) :
    Coordinates S g (a+b+(stepCost d+d)) (x*y) := by
  intro i
  rw [← Scalar.action_vec,show a+b+(stepCost d+d) = a+stepCost d+b+d by omega]
  exact matvec hx.action hy i

variable [NeZero d]

def arrayGauge (S : ℚ → Prop) (g : Generator ℚ E c) : Gauge (FieldVec g.b) where
  short := Coordinates S g
  loss := stepCost d+d
  mono h hx i := (hx i).mono h
  zero b i := by rw [read_zero,Pi.zero_apply]; exact Expression.zero.mono (Nat.zero_le _)
  one := by
    intro i
    rw [← g.unit_eq,unit]
    split
    · exact Expression.one
    · exact Expression.zero
  neg := by
    intro b x hx i
    rw [← zero_sub,read_sub,read_zero,Pi.sub_apply,Pi.zero_apply,zero_sub]
    exact (hx i).neg
  plus := by
    intro b x y hx hy i
    rw [read_add,Pi.add_apply]
    exact (hx i).add (hy i)
  times hx hy := Coordinates.times hx hy

theorem source_lift {x : ℚ} (g : Generator ℚ E c) (hx : Expression S a x) :
    (arrayGauge S g).short a (inclusion g.b x) := by
  intro i
  simp only [read_inclusion,← read_one,← g.unit_eq,Uniform.unit]
  split
  · rwa [mul_one]
  · rw [mul_zero]; exact Expression.zero.mono (Nat.zero_le _)

theorem letter_height (S : ℚ → Prop) (g : Generator ℚ E c) (h : l ≤ d) :
    Letters (arrayGauge S g) (Flag.letter (letters g.b h)) l := by
  have hh : Letters (arrayGauge S g) (letters g.b h) 0 := by
    refine ⟨1,one_ne_zero,(arrayGauge S g).one,fun i => ?_⟩
    rw [one_mul]
    intro j
    rw [letters,Scalar.single,load_store]
    split
    · exact Expression.one
    · exact Expression.zero
  simpa only [zero_add] using hh.all

omit [NeZero d] in
theorem inverse_action {b : Module.Basis (Fin d) ℚ E} (x : FieldVec b) (hx : x ≠ 0) :
    (Scalar.action x)⁻¹ = Scalar.action (x⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  have hh := action_vec (x⁻¹) (x * Scalar.single b j)
  rw [inv_mul_cancel_left₀ hx] at hh
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.one_apply,Scalar.action,Scalar.single]
    using congrFun hh i

def unpack (g : Generator ℚ E c) (A : Matrix I J (FieldVec g.b)) :
    Matrix (Fin d) (I × J) ℚ :=
  Matrix.of fun i p => load (A p.1 p.2) i

def expanded (d b : ℕ) := d*(b+stepCost d+d)+b+d

theorem decode {A : Matrix I J (FieldVec g.b)}
    (h : Table (arrayGauge S g) A b) :
    Table (syntaxGauge S) (unpack g A) (expanded d b) := by
  obtain ⟨e,he,he',h₁⟩ := h
  let N : Matrix (Fin d) (I × J) ℚ := Matrix.of fun i p => load (e*A p.1 p.2) i
  have hm : Table (syntaxGauge S) (Scalar.action e) (b+stepCost d) := by
    refine ⟨1,one_ne_zero,Expression.one.mono (Nat.zero_le _),fun i j => ?_⟩
    rw [one_mul]
    exact Coordinates.action (g:=g) he' i j
  have hn : Table (syntaxGauge S) N b := by
    refine ⟨1,one_ne_zero,Expression.one.mono (Nat.zero_le _),fun i p => ?_⟩
    rw [one_mul]
    exact h₁ p.1 p.2 i
  have hr : (Scalar.action e)⁻¹ * N = unpack g A := by
    rw [inverse_action e he]
    ext i p
    change ((Scalar.action e⁻¹).mulVec (load (e*A p.1 p.2))) i = load (A p.1 p.2) i
    rw [action_vec,inv_mul_cancel_left₀ he]
  have hs := hm.inverseAll.times hn
  rw [hr,Fintype.card_fin] at hs
  exact hs

theorem coordinate_fraction {A : Matrix I J (FieldVec g.b)}
    (h : Table (arrayGauge S g) A b) (i : I) (j : J) (k : Fin d) :
    Fraction S (expanded d b) (load (A i j) k) :=
  table_fraction (decode h) k (i,j)

end WLMI.FieldHeight
