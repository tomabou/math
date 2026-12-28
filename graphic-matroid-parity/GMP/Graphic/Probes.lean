import GMP.Graphic.Pivot
import UMP.FrozenPivot

/-!
# Two probes through a reverse elimination log

The full contact block contains the row and column of every auxiliary
pair. The previous matrix is obtained by a Schur pivot. The reverse
condition and nonzero pivots are the precise UMP predicates. We prove
the row and column readout rules for external and private probes,
preservation of the mutual entry, and the bordered determinant identity.
-/

namespace GMP.Graphic

open Matrix UMP.Frozen

theorem bit_one {x : Bit} (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ b : Bit, b ≠ 0 → b = 1) x h

variable {I : Type} [Fintype I] [DecidableEq I]

def border (F : Mat I I) (r c : Vec I) (d : Bit) : Mat (I ⊕ Unit) (I ⊕ Unit) :=
  fromBlocks F (Matrix.of fun i _ => c i)
    (Matrix.of fun _ j => r j) (Matrix.of fun _ _ => d)

theorem border_det (F : Mat I I) (hf : F.det ≠ 0) (r c : Vec I) (d : Bit) :
    (border F r c d).det = d + r ⬝ᵥ F⁻¹ *ᵥ c := by
  let _ := Matrix.invertibleOfIsUnitDet F (isUnit_iff_ne_zero.mpr hf)
  rw [border, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, det_unique (n := Unit),
    bit_one hf, one_mul, Matrix.sub_apply, Matrix.mul_assoc, sub_eq_add_neg, CharTwo.neg_eq]
  rfl

namespace Probes

open UMP.Frozen.Pivot

variable {V : Type} {A : V → V → Bit} {ps : List (Pivot V)} {x y : V}

/-- No probe is adjacent to any tip. Only row-to-column entries are stored. -/
def Shield (A : V → V → Bit) (ps : List (Pivot V)) (x y : V) : Prop :=
  ∀ p ∈ ps, if p.tipRow then A p.row y = 0 else A x p.col = 0

theorem transfer {p : Pivot V} (h : Shield A (p::ps) x y)
    (ha : ∀ q ∈ ps, q.Avoids A p) : Shield (p.eliminate A) ps x y := by
  intro q hq
  have a := ha q hq
  have b := h q (List.mem_cons_of_mem _ hq)
  cases et : q.tipRow <;> simp [Avoids, et] at a b ⊢ <;> simp [eliminate, a, b]

theorem mutual_eq (rev : Reverse A ps) (sh : Shield A ps x y) :
    run A ps x y = A x y := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
    rw [run, ih (rev.2.2.transfer rev.2.1) (transfer sh rev.2.1)]
    have e := sh p List.mem_cons_self
    split at e <;> simp [eliminate, e]

/-- Pull a vector of column labels through a list of inverse substitutions.
All updates can use the initial table because of the earlier-tip condition. -/
def pullColumns {E : Type} [AddCommMonoid E] [Module Bit E]
    (A : V → V → Bit) : List (Pivot V) → (V → E) → (V → E)
  | [], u => u
  | p::qs, u => pullColumns A qs
      (if p.tipRow then fun j => u j + A p.row j • u p.col else u)

def pullRows {E : Type} [AddCommMonoid E] [Module Bit E]
    (A : V → V → Bit) : List (Pivot V) → (V → E) → (V → E)
  | [], u => u
  | p::qs, u => pullRows A qs
      (if p.tipRow then u else fun i => u i + A i p.col • u p.row)

variable {E D : Type} [AddCommMonoid E] [Module Bit E] [AddCommMonoid D] [Module Bit D]

theorem pullColumns_congr {B : V → V → Bit}
    (h : ∀ p ∈ ps, p.tipRow = true → ∀ j, A p.row j = B p.row j) (u : V → E) :
    pullColumns A ps u = pullColumns B ps u := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    have h₁ := h p List.mem_cons_self
    have h₂ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [pullColumns, pullColumns, h₂]
    cases ht : p.tipRow
    · rfl
    · simp only [ite_true, h₁ ht]

theorem pullRows_congr {B : V → V → Bit}
    (h : ∀ p ∈ ps, p.tipRow = false → ∀ i, A i p.col = B i p.col) (u : V → E) :
    pullRows A ps u = pullRows B ps u := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    have h₁ := h p List.mem_cons_self
    have h₂ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [pullRows, pullRows, h₂]
    cases ht : p.tipRow
    · simp only [Bool.false_eq_true, ite_false, h₁ ht]
    · rfl

theorem pullColumns_map (A : V → V → Bit) (ps : List (Pivot V)) (u : V → E)
    (φ : E →ₗ[Bit] D) :
    pullColumns A ps (φ ∘ u) = φ ∘ pullColumns A ps u := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [pullColumns, pullColumns]
    split
    · rw [← ih]
      congr 1
      ext
      simp
    · exact ih _

theorem pullRows_map (A : V → V → Bit) (ps : List (Pivot V)) (u : V → E)
    (φ : E →ₗ[Bit] D) :
    pullRows A ps (φ ∘ u) = φ ∘ pullRows A ps u := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [pullRows, pullRows]
    split
    · exact ih _
    · rw [← ih]
      congr 1
      ext
      simp

theorem right (rev : Reverse A ps) (sh : Shield A ps x y) :
    run A ps x = pullColumns A ps (A x) := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
    rw [run, ih (rev.2.2.transfer rev.2.1) (transfer sh rev.2.1), pullColumns]
    have h : ∀ q ∈ ps, q.tipRow = true → ∀ j, p.eliminate A q.row j = A q.row j := by
      intro q hq he j
      have hc := rev.2.1 q hq
      simp [Avoids, he] at hc
      simp [eliminate, hc]
    rw [pullColumns_congr h]
    congr 1
    have hx := sh p List.mem_cons_self
    cases ht : p.tipRow <;> simp [ht] at hx ⊢ <;>
      ext j <;> simp [eliminate, hx, bit_one rev.1, sub_eq_add_neg, CharTwo.neg_eq, mul_comm]

theorem below (rev : Reverse A ps) (sh : Shield A ps x y) :
    (fun i => run A ps i y) = pullRows A ps (fun i => A i y) := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
    simp only [run]
    rw [ih (rev.2.2.transfer rev.2.1) (transfer sh rev.2.1), pullRows]
    have h : ∀ q ∈ ps, q.tipRow = false → ∀ i, p.eliminate A i q.col = A i q.col := by
      intro q hq he i
      have hc := rev.2.1 q hq
      simp [Avoids, he] at hc
      simp [eliminate, hc]
    rw [pullRows_congr h]
    congr 1
    have hy := sh p List.mem_cons_self
    cases ht : p.tipRow <;> simp [ht] at hy ⊢ <;>
      ext i <;> simp [eliminate, hy, bit_one rev.1, sub_eq_add_neg, CharTwo.neg_eq]

variable {n : ℕ}

def front (x : V) (u : Fin n → V) := Fin.cons (α := fun _ => V) x u

def rest (A : V → V → Bit) (ps : List (Pivot V)) (u v : Fin n → V) :=
  Matrix.of fun i j => run A ps (u i) (v j)

theorem expanded (rev : Reverse A ps) (sh : Shield A ps x y) (u v : Fin n → V) :
    (block A ps (front x u) (front y v)).det =
      (border (rest A ps u v) (pullColumns A ps (A x) ∘ v)
        (pullRows A ps (fun i => A i y) ∘ u) (A x y)).det := by
  rw [rev.det_block, bit_one rev.nonzero, one_mul, ← det_submatrix_equiv_self (shift n)]
  congr 1
  rw [← right rev sh, ← below rev sh, ← mutual_eq rev sh]
  ext (i|i) (j|j) <;>
    simp [shift_left, shift_right, front, border, rest]

/-- The normalization part of (B1), for the actual determinant of the
paired insertion log with both probes attached. -/
theorem two_probes (rev : Reverse A ps) (sh : Shield A ps x y)
    (u v : Fin n → V) (hf : (rest A ps u v).det ≠ 0) :
    (block A ps (front x u) (front y v)).det =
      A x y + (pullColumns A ps (A x) ∘ v) ⬝ᵥ
        (rest A ps u v)⁻¹ *ᵥ (pullRows A ps (fun i => A i y) ∘ u) := by
  rw [expanded rev sh, border_det _ hf]

/-- All external measurements commute with pulling the original coordinates.
Choosing a coordinate projection as the measurement also covers a private
probe pointing at a single terminal. -/
theorem measured (rev : Reverse A ps) (sh : Shield A ps x y)
    (u v : Fin n → V) (hf : (rest A ps u v).det ≠ 0)
    (s : V → E) (t : V → D) (l : E →ₗ[Bit] Bit) (r : D →ₗ[Bit] Bit)
    (hx : A x = l ∘ s) (hy : (fun i => A i y) = r ∘ t) :
    (block A ps (front x u) (front y v)).det =
      A x y + (l ∘ pullColumns A ps s ∘ v) ⬝ᵥ
        (rest A ps u v)⁻¹ *ᵥ (r ∘ pullRows A ps t ∘ u) := by
  rw [two_probes rev sh u v hf]
  have ex : pullColumns A ps (A x) = l ∘ pullColumns A ps s := by
    rw [hx, pullColumns_map]
  have ey : pullRows A ps (fun i => A i y) = r ∘ pullRows A ps t := by
    rw [hy, pullRows_map]
  rw [ex, ey]
  rfl

end Probes
end GMP.Graphic
