import WLMI.Height.Lineage
import WLMI.History.Inputs

/-!
# Binary input, rational extension coordinates and reduced numerators

Convert the uniform bound for retained dictionaries to the reduced
integer bounds used by the history analysis. The polynomial is valid on
arbitrary guarded paths, including those with invalid child proposals.
-/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin

variable {ι α K : Type} [Field K] {n N r R u b l : ℕ}

theorem Entries.ofCommon {A : Matrix ι α ℚ} {xs : List ℚ}
    (h : WeightBits.Common xs b) (ha : ∀ i j, A i j ∈ xs) : Entries A b := by
  obtain ⟨d,hd,hb,he⟩ := h
  refine ⟨(d:ℤ),by exact_mod_cast hd.ne',?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hb
  · intro i j
    obtain ⟨z,hz,ht⟩ := he _ (ha i j)
    refine ⟨z,?_,?_⟩
    · rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    · rw [Int.cast_natCast,mul_comm,ht]

theorem Entries.reduced {A : Matrix ι α ℚ} (h : Entries A b) (i : ι) (j : α) :
    WeightBits.Height (A i j) b := by
  obtain ⟨d,hd,hb,he⟩ := h
  obtain ⟨z,hz,ht⟩ := he i j
  rw [← Int.natCast_natAbs] at hb hz
  have hv : WeightBits.AtDen d.natAbs b (A i j) := by
    rcases le_total 0 d with h | h
    · refine ⟨z,by exact_mod_cast hz,?_⟩
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h,mul_comm,ht]
    · refine ⟨-z,by rw [Int.natAbs_neg]; exact_mod_cast hz,?_⟩
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,Int.cast_neg,
        mul_neg,mul_comm,ht]
  exact hv.height (Int.natAbs_pos.mpr hd) (by exact_mod_cast hb)

theorem inputTables (A B : Mat ℚ r N) :
    Table rational A (History.matrixBits A B) ∧ Table rational B (History.matrixBits A B) := by
  have hc := History.matrix_common A B
  rw [rational_table,rational_table]
  exact ⟨Entries.ofCommon hc (fun i j => List.mem_append_left _ (History.mem_enumerate A i j)),
    Entries.ofCommon hc (fun i j => List.mem_append_right _ (History.mem_enumerate B i j))⟩

theorem Entries.extension [CharZero K] {θ : K} {H : ℕ} {c : Fin (n+1) → ℤ}
    (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c)
    {A : Matrix ι α ℚ} (ha : Entries A b) :
    Table (powerGauge hc he) (A.map (algebraMap ℚ K)) b := by
  obtain ⟨d,hd,hb,h⟩ := ha
  refine ⟨(d:K),by exact_mod_cast hd,Coords.int θ n hb,?_⟩
  intro i j
  obtain ⟨z,hz,ht⟩ := h i j
  have h' := congrArg (algebraMap ℚ K) ht
  rw [map_mul,map_intCast,map_intCast] at h'
  rw [Matrix.map_apply,h']
  exact Coords.int θ n hz

variable {U V : Mat ℚ r N} {s : Alphabet ℚ u}

/-- Reduced bit lengths at the dense exit of every rational lineage. -/
theorem Lineage.reduced {D : Family ℚ n} (h : Lineage U V R s (.dense D))
    (hs : Letters rational (letter s) l) (i : Fin n) (j : Color (Fin n)) :
    WeightBits.Height (D i j) (inputBudget (History.matrixBits U V) l N r R 0) := by
  obtain ⟨hu,hv⟩ := inputTables U V
  exact ((rational_table _).mp (h.table hu hv hs)).reduced i j

theorem Lineage.factors {A : Pack ℚ n R} (h : Lineage U V R s (.pack A))
    (hs : Letters rational (letter s) l) (i : Fin n) (j : Fin R) :
    let B := inputBudget (History.matrixBits U V) l N r R 0
    WeightBits.Height (A.1 i j) B ∧ WeightBits.Height (A.2.1 j i) B := by
  obtain ⟨hu,hv⟩ := inputTables U V
  obtain ⟨hl,hr⟩ := h.panels hu hv hs
  exact ⟨((rational_table _).mp hl).reduced i (.inr j),((rational_table _).mp hr).reduced j i⟩


namespace Ticket
open WLMI.Uniform

variable {a : ℕ} (c : Fin (a+1) → ℕ)
local instance fieldIrred : Fact (Irreducible (Equation.rational c)) :=
  ⟨Equation.irreducible c (Nat.succ_pos a)⟩

local instance fieldChar : CharZero (FieldOf c) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (FieldOf c)).injective

/-- An explicit rational coordinate table, indexed by the entries of A. -/
def coordinates (A : Matrix ι α (FieldOf c)) : Matrix (Fin (a+1)) (ι × α) ℚ :=
  Matrix.of fun j e =>
    (Equation.has_basis c (Nat.succ_pos a)).choose.repr (A e.1 e.2) j

theorem coordinates_eval {A : Matrix ι α (FieldOf c)} (i : ι) (j : α) :
    evalRat (root c) ((coordinates c A).col (i,j)) = A i j := by
  let B := (Equation.has_basis c (Nat.succ_pos a)).choose
  have he (k : Fin (a+1)) : B k = root c ^ k.val :=
    (Equation.has_basis c (Nat.succ_pos a)).choose_spec.1 k
  have hh := B.sum_repr (A i j)
  simp only [he,Rat.smul_def] at hh
  exact hh

variable (hc : ∀ i, c i < 2^(3*(a+1)))

theorem coordHeight {A : Matrix ι α (FieldOf c)} (h : Table (gauge c hc) A b)
    (i : ι) (j : α) (k : Fin (a+1)) :
    WeightBits.Height (coordinates c A k (i,j))
      ((a+1)*(b+a*(3*(a+1)+2+1)+(a+1))) :=
  (Ticket.decode c hc h (coordinates_eval c)).reduced k (i,j)

theorem liftInput {A : Matrix ι α ℚ} (h : Table rational A b) :
    Table (gauge c hc) (A.map (algebraMap ℚ (FieldOf c))) b :=
  ((rational_table _).mp h).extension (c:=coeff c) (H:=3*(a+1)+2)
    (fun j => Equation.adjusted_bound (c j) (hc j)) (relation c)

def alphabet (u : ℕ) : Alphabet (FieldOf c) u := fun i => root c ^ i.val

theorem sampled (u : ℕ) :
    Letters (gauge c hc) (letter (alphabet c u)) (u*(3*(a+1)+2+1)+u) :=
  Letters.rootPowers (c:=coeff c) (H:=3*(a+1)+2)
    (fun j => Equation.adjusted_bound (c j) (hc j)) (relation c) u

/-- Explicit polynomial in the matrix encoding length, dimensions,
letter width, and extension degree. -/
def bitBudget (a b u N r R : ℕ) :=
  let L := a*(3*(a+1)+2+1)+(a+1)
  let l := u*(3*(a+1)+2+1)+u
  (a+1)*(inputBudget b l N r R L+L)

variable [DecidableEq (FieldOf c)]
include hc

/-- All coefficient registers in a retained dense table are short. -/
theorem dense {D : Family (FieldOf c) n}
    (h : Lineage (U.map (algebraMap ℚ (FieldOf c))) (V.map (algebraMap ℚ (FieldOf c)))
      R (alphabet c u) (.dense D))
    (i : Fin n) (j : Color (Fin n)) (k : Fin (a+1)) :
    WeightBits.Height (coordinates c D k (i,j))
      (bitBudget a (History.matrixBits U V) u N r R) := by
  obtain ⟨hu,hv⟩ := inputTables U V
  have ht := h.table (liftInput c hc hu) (liftInput c hc hv) (sampled c hc u)
  unfold bitBudget
  dsimp only
  rw [← Nat.add_assoc _ (a*(3*(a+1)+2+1)) (a+1)]
  exact coordHeight c hc ht i j k

/-- The same polynomial controls both factors separately. -/
theorem factors {A : Pack (FieldOf c) n R}
    (h : Lineage (U.map (algebraMap ℚ (FieldOf c))) (V.map (algebraMap ℚ (FieldOf c)))
      R (alphabet c u) (.pack A))
    (i : Fin n) (j : Fin R) (k : Fin (a+1)) :
    let B := bitBudget a (History.matrixBits U V) u N r R
    WeightBits.Height (coordinates c A.1 k (i,j)) B ∧
    WeightBits.Height (coordinates c A.2.1 k (j,i)) B := by
  obtain ⟨hu,hv⟩ := inputTables U V
  obtain ⟨hl,hr⟩ := h.panels (liftInput c hc hu) (liftInput c hc hv) (sampled c hc u)
  have hx : Table (gauge c hc) A.1 _ := hl.select Sum.inr
  dsimp only [bitBudget]
  rw [← Nat.add_assoc _ (a*(3*(a+1)+2+1)) (a+1)]
  exact ⟨coordHeight c hc hx i j k,coordHeight c hc hr j i k⟩

end Ticket

/-- Identity columns and random binary dummy columns do not change the
common height. This also covers a mask which misses the required rows. -/
theorem Table.dummy {g : Gauge K} {A : Mat K r N} (h : Table g A b)
    (left : Bool) (x : Dummy.Points r) :
    Table g (Matrix.of (Dummy.side left x A)) b := by
  obtain ⟨d,hd,hs,he⟩ := h
  refine ⟨d,hd,hs,?_⟩
  intro i e
  simp only [Matrix.of_apply,Dummy.side,Dummy.vector]
  split
  · exact he _ _
  split <;> split
  all_goals first | rw [mul_one]; exact hs | rw [mul_zero]; exact g.zero _

/-- All choices of a method-two sum from the two input tables, in any
order and even with repetitions. -/
theorem inputLetters {m : ℕ} {v : Fin m → ℚ}
    (hm : ∀ i, v i ∈ History.enumerate U ++ History.enumerate V)
    (w : Fin m → Bool) (l : ℕ) :
    Letters rational (letter (fun i : Fin l => (∑ j, if w j then v j else 0)^i.val))
      (l*(History.matrixBits U V+m)+l) := by
  have h : Table rational (Matrix.of (fun _ : Unit => v)) (History.matrixBits U V) :=
    (rational_table _).mpr (Entries.ofCommon (History.matrix_common U V) (fun _ j => hm j))
  obtain ⟨d,hd,hb,he⟩ := h
  have hv : Letters rational v (History.matrixBits U V) := ⟨d,hd,hb,he ()⟩
  exact hv.subsetPowers w l

/-- Feed the actual dummy matrices into an arbitrary guarded lineage,
keeping the original input length in the bound. -/
theorem Lineage.padded {g : Gauge K} {A B : Mat K r N} [DecidableEq K]
    {D : Dictionary K R} {s : Alphabet K u} {x : Dummy.Points r}
    (h : Lineage (Matrix.of (Dummy.side true x A)) (Matrix.of (Dummy.side false x B)) R s D)
    (ha : Table g A b) (hb : Table g B b) (hs : Letters g (letter s) l) :
    D.ok g l (inputBudget b l (Dummy.size r N) r R g.loss) :=
  h.bound (ha.dummy true x) (hb.dummy false x) hs

end WLMI.Height
end
