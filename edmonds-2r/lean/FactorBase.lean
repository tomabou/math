import Elim

/-! # Explicit coordinates for rank-two updates

A rectangular generalized inverse, supported on the selected minor, provides
a pair of factors without any choice of vector-space basis. An injection into
`Bool` pads a zero- or one-column factor with zero coordinates. All choices
of indices depend only on the pivot path.
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank

abbrev MatUpdate (I J K F : Type) [Field F] := Update I F (K → F) (J → F)

variable {I J K F : Type} [Field F]

namespace Factor

/-- Slot `false` is the first coordinate of a two-dimensional block. -/
def pair (F : Type) [Field F] : V F ≃ₗ[F] (Bool → F) where
  toFun v b := if b then v.2 else v.1
  invFun v := (v false, v true)
  left_inv _ := rfl
  right_inv v := by funext b; cases b <;> rfl
  map_add' _ _ := by funext b; cases b <;> rfl
  map_smul' _ _ := by funext b; cases b <;> rfl

theorem pair_unit (b : Bool) :
    pair F (if b then f F else e F) = Pi.single b 1 := by
  funext a
  cases a <;> cases b <;> simp [pair, e, f]

variable {r : ℕ} (g : Fin r → K) (t : Fin r ↪ Bool)

/-- The two channels are read directly from the selected columns. -/
def columns (A : Matrix J K F) : Matrix J Bool F :=
  Matrix.of fun i b => Function.extend t (fun a => A i (g a)) (fun _ => 0) b

/-- The dual channels are read directly from the selected rows of `G * A`. -/
def rows (H : Matrix K K F) : Matrix Bool K F :=
  Matrix.of fun b j => Function.extend t (fun a => H (g a) j) (fun _ => 0) b

theorem columns_in (A : Matrix J K F) (i : J) (a : Fin r) :
    columns g t A i (t a) = A i (g a) :=
  t.injective.extend_apply (fun a => A i (g a)) (fun _ => 0) a

theorem rows_in (H : Matrix K K F) (a : Fin r) (j : K) :
    rows g t H (t a) j = H (g a) j :=
  t.injective.extend_apply (fun a => H (g a) j) (fun _ => 0) a

theorem columns_out (A : Matrix J K F) (i : J) (b : Bool) (hb : b ∉ Set.range t) :
    columns g t A i b = 0 :=
  Function.extend_apply' (fun a => A i (g a)) (fun _ => 0) b hb

theorem rows_out (H : Matrix K K F) (b : Bool) (j : K) (hb : b ∉ Set.range t) :
    rows g t H b j = 0 :=
  Function.extend_apply' (fun a => H (g a) j) (fun _ => 0) b hb

variable [Fintype K] [DecidableEq K]

/-- The `J × 2` and `2 × K` arrays multiply to the original coefficient. -/
theorem multiply [Fintype J] [DecidableEq J] (A : Matrix J K F) (G : Matrix K J F)
    {f : Fin r → J} (valid : Elim.Valid A G f g) (piv : A * G * A = A) :
    columns g t A * rows g t (G * A) = A := by
  ext i j
  calc
    _ = ∑ a, A i (g a) * (G * A) (g a) j := by
      rw [Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective t t.injective
      · intro b hb
        rw [columns_out g t A i b hb, zero_mul]
      · intro a
        rw [columns_in, rows_in]
    _ = (A * (G * A)) i j := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_of_injective g valid.injCol _ _
        (fun k hk => by simp [Matrix.mul_apply, valid.suppCol k hk]) (fun _ => rfl)
    _ = A i j := by rw [← Matrix.mul_assoc, piv]

variable [Fintype I] (U : I → Matrix J Bool F) (L : I → Matrix Bool K F)

/-- Stack the two-coordinate factors over all variables. -/
def assemble : MatUpdate I J K F where
  U := ∑ i, Matrix.toLin' (U i) ∘ₗ (pair F).toLinearMap ∘ₗ pr i
  L := LinearMap.pi fun i => (pair F).symm.toLinearMap ∘ₗ Matrix.toLin' (L i)

theorem assemble_U [DecidableEq I] (i : I) (v : V F) :
    (assemble U L).U (ins i v) = Matrix.toLin' (U i) (pair F v) := by
  unfold assemble
  dsimp only
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem assemble_L (y : K → F) (i : I) :
    pair F ((assemble U L).L y i) = Matrix.toLin' (L i) y :=
  (pair F).apply_symm_apply _

theorem assemble_factors [DecidableEq I] (B : I → Matrix J K F)
    (h : ∀ i, U i * L i = B i) :
    Factors (assemble U L) (fun i => Matrix.toLin' (B i)) := by
  intro i y
  rw [assemble_U, assemble_L, ← Matrix.toLin'_mul_apply, h]

end Factor

variable [Fintype K] [DecidableEq K]
variable [Fintype J] [DecidableEq J]

/-- Test one ordinary matrix coordinate of the Schur complement. -/
def matEntry (s : MatUpdate I J K F) (A : Matrix J K F) (G : Matrix K J F)
    (i : J) (j : K) : Net I F :=
  s.entry (Matrix.toLin' A) (Matrix.toLin' G) (LinearMap.proj i) (Pi.single j 1)

theorem matEntry_zeros (s : MatUpdate I J K F) (A : Matrix J K F) (G : Matrix K J F)
    (x : I → F) :
    s.schur (Matrix.toLin' A) (Matrix.toLin' G) x = 0 ↔
      ∀ i j, (matEntry s A G i j).h x = 0 := by
  constructor
  · intro eq i j
    rw [matEntry, Update.entry_h, eq, LinearMap.zero_apply, map_zero]
  · intro h
    apply (Pi.basisFun F K).ext
    intro j
    rw [Pi.basisFun_apply]
    exact funext fun i => h i j

theorem mat_pivot {A : Matrix J K F} {G : Matrix K J F} (h : A * G * A = A) :
    Pivot (Matrix.toLin' A) (Matrix.toLin' G) := by
  intro y
  rw [← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply, h]

end SymbolicRank
