import AlgorithmGrid
import ModelErase
import WSErase
import SCRational

/-!
# A single program independent of input precision

The direct program is generated with the zero height function and without
an input bit limit. We prove equality of its syntax with the corresponding
programs justified at arbitrary input heights. Changing the instrument of
the interpreter preserves its return value and arithmetic operation count.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Algorithm
open Carrier WS

variable {F : Type} [Field F] {r c n d g : ℕ}

def directCost (s : Budget d) (L r c n H : ℕ) :=
  let g := gridSize s n
  1+gridCost g+1+answerCost s L r c n g H g+1

def certDirect [Height F] (s : Budget d) (L H : ℕ) :
    Cert F (fun p : Input r c n F => InputBound H p)
      (fun p => answer s L p (naturals F (gridSize s n))) (directCost s L r c n H) := by
  let g := gridSize s n
  let z := Cert.id (F := F) (P := fun p : Input r c n F => InputBound H p)
  exact (z.pair (certNaturals g)).thenDo (certAnswer s L H g)
    (fun _ h => ⟨h,naturals_bound F g⟩)

section Erasure
variable (h h' : Height F) (s : Budget d) (L H H' a a' : ℕ)

theorem erase_select (G G' W W' : ℕ) :
    plain a (letI := h; certSelect (F := F) (r := r) (c := c) (n := n) (g := g) L H G W) =
    plain a' (letI := h'; certSelect (F := F) (r := r) (c := c) (n := n) (g := g) L H' G' W') := by
  apply Erase.optCase
  · apply erase_findSmall (X := Trials r c n g F) (p := stepTest) (a := a) (a' := a')
    · rfl
    · rfl
  · rfl
  · rfl

theorem erase_locate (G G' X X' T T' : ℕ) :
    plain a (letI := h; certLocate (F := F) (r := r) (c := c) (n := n) (g := g) s L H G X T) =
    plain a' (letI := h'; certLocate (F := F) (r := r) (c := c) (n := n) (g := g) s L H' G' X' T') := by
  apply Erase.two
  · rfl
  apply Erase.two
  · rfl
  apply Erase.seq
  · exact Erase.two rfl (Erase.seq rfl (erase_saturate F h h' s L T T' G G' g n a a'))
  · rfl

theorem erase_phase (G G' X X' : ℕ) :
    plain a (letI := h; certPhase (F := F) (r := r) (c := c) (n := n) (g := g) s L H G X) =
    plain a' (letI := h'; certPhase (F := F) (r := r) (c := c) (n := n) (g := g) s L H' G' X') := by
  apply Erase.seq
  · rfl
  apply Erase.seq
  · exact erase_locate h h' s L H H' a a' G G' X X'
      (arrayHeight r c n H X) (arrayHeight r c n H' X')
  · exact erase_select h h' L H H' a a' G G' (X+shiftSize s n G+1) (X'+shiftSize s n G'+1)

theorem erase_answer (G G' : ℕ) :
    plain a (letI := h; certAnswer (F := F) (r := r) (c := c) (n := n) (g := g) s L H G) =
    plain a' (letI := h'; certAnswer (F := F) (r := r) (c := c) (n := n) (g := g) s L H' G') := by
  apply Erase.seq
  · rfl
  apply Erase.seq
  · apply Erase.two
    · rfl
    · exact Erase.loop rfl (erase_phase h h' s L H H' a a' G G'
        (reach s n G c) (reach s n G' c))
  · rfl

theorem erase_direct :
    plain a (letI := h; certDirect (F := F) (r := r) (c := c) (n := n) s L H) =
    plain a' (letI := h'; certDirect (F := F) (r := r) (c := c) (n := n) s L H') := by
  exact Erase.seq rfl (erase_answer h h' s L H H' a a' (gridSize s n) (gridSize s n))

end Erasure

/-- The compiled syntax takes only matrix coefficients as input. -/
def directProgram (s : Budget d) (L : ℕ) (F : Type) [Field F] (r c n : ℕ) :
    Code F (Input r c n F) ℕ :=
  letI := trivialHeight F
  plain (directCost s L r c n 0) (certDirect (F := F) (r := r) (c := c) (n := n) s L 0)

theorem direct_spec [h : Height F] (s : Budget d) (L H : ℕ)
    {p : Input r c n F} (hp : InputBound H p) :
    let z := (directProgram s L F r c n).run p
    z.value = answer s L p (naturals F (gridSize s n)) ∧
    z.steps ≤ directCost s L r c n H ∧ z.peak ≤ directCost s L r c n H := by
  let b := directCost s L r c n H
  let t := (certDirect (F := F) (r := r) (c := c) (n := n) s L H).lower (direct F b)
  have eq : directProgram s L F r c n = t.code :=
    erase_direct (r := r) (c := c) (n := n) (trivialHeight F) h s L 0 H
      (directCost s L r c n 0) b
  rw [eq]
  have ok := t.spec le_rfl p hp p ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨Eq.symm ok.ok,ok.time.trans (Nat.mul_one b).le,ok.height⟩

/-- Independent of the input height, including the operations for making
the grid and all unsuccessful passes. -/
theorem direct_time [h : Height F] (s : Budget d) (L : ℕ) (p : Input r c n F) :
    ((directProgram s L F r c n).run p).steps ≤ directCost s L r c n 0 := by
  have he := Code.erase h (trivialHeight F) (directProgram s L F r c n) p
  rw [he.2]
  letI := trivialHeight F
  exact (direct_spec s L 0 (p := p)
    ⟨fun _ _ => le_rfl,fun _ _ _ => le_rfl⟩).2.1

theorem direct_correct [h : Height F] [CharZero F] {s : Budget d} {L : ℕ}
    (cover : Covers s 1 L) {p : Input r c n F} (valid : Valid d p) :
    ((directProgram s L F r c n).run p).value = target p := by
  have he := Code.erase h (trivialHeight F) (directProgram s L F r c n) p
  rw [he.1]
  letI := trivialHeight F
  letI : Infinite F := Infinite.of_injective _ (Nat.cast_injective (R := F))
  exact (direct_spec s L 0 (p := p)
    ⟨fun _ _ => le_rfl,fun _ _ _ => le_rfl⟩).1.trans
    (answer_correct cover (grid_big (naturals_injective _)) valid)

theorem poly_directCost {Y : Type} {size R C N H : Y → ℕ} (s : Budget d) (L : ℕ)
    (hr : PBound size R) (hc : PBound size C) (hn : PBound size N) (hh : PBound size H) :
    PBound size (fun y => directCost s L (R y) (C y) (N y) (H y)) := by
  have g := poly_gridSize s hn
  have build := ((PBound.const 1).add (poly_gridCost g)).add (.const 1)
  exact (build.add (poly_answerCost s L hr hc hn g hh g)).add (.const 1)

/-- The ordinary bit length of each input entry includes the sign and
both parts of the reduced rational. -/
def InputBits (B : ℕ) (p : Input r c n ℚ) : Prop :=
  (∀ i j, ratBits (p.1 i j) ≤ B) ∧ ∀ k i j, ratBits (p.2 k i j) ≤ B

theorem InputBits.height {B : ℕ} {p : Input r c n ℚ} (hb : InputBits B p) : InputBound B p :=
  ⟨fun i j => (ht_le_ratBits _).trans (hb.1 i j),
    fun k i j => (ht_le_ratBits _).trans (hb.2 k i j)⟩

/-- This includes inputs and all scalar operands and results in the
execution. It also covers the unreduced signed pair and all Euclidean
remainders inside a binary rational field operation. -/
def BitBound (inputHeight : ℕ) (z : Outcome ℕ) (B : ℕ) : Prop :=
  let h := max inputHeight z.peak
  h ≤ B ∧
  (∀ x : ℚ, ht x ≤ h → ratBits x ≤ B) ∧
  ∀ (op : BinOp) (x y : ℚ), ht x ≤ h → ht y ≤ h →
    let a := Rational.raw x y op
    let w := (a.1.natAbs,a.2.natAbs)
    (a.1 : ℚ) / (a.2 : ℚ) = op.apply x y ∧
    (∀ i, ((Rational.step^[i]) w).1.size ≤ B ∧ ((Rational.step^[i]) w).2.size ≤ B) ∧
    (Rational.step^[2*B]) w = (0,Nat.gcd w.1 w.2)

theorem bitBound_of_peak {z : Outcome ℕ} {inputHeight B : ℕ}
    (le : 2*(inputHeight+z.peak)+3 ≤ B) : BitBound inputHeight z B := by
  let h := max inputHeight z.peak
  have hle : 2*h+3 ≤ B := by dsimp [h]; omega
  refine ⟨show h ≤ B by omega,fun x hx => (ratBits_le hx).trans hle,?_⟩
  intro op x y hx hy
  have e := Rational.raw_bits hx hy op
  have n : (Rational.raw x y op).1.natAbs.size ≤ B := e.1.trans (by omega)
  have d : (Rational.raw x y op).2.natAbs.size ≤ B := e.2.trans (by omega)
  exact ⟨Rational.raw_value _ _ _,Rational.gcd_bits ⟨n,d⟩,Rational.gcd_bound _ _ n⟩

end BoundedRank.Algorithm
