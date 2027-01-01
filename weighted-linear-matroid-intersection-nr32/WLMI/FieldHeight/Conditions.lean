import WLMI.FieldHeight.Expressions
import WLMI.BodyHeight.Consequence

/-!
# A tape criterion using only algebraic representations

The hypotheses concern the origin of the operands. They do not compare
the sizes of any evaluated rational or integer with a numerical cap.
-/
noncomputable section
namespace WLMI.FieldHeight
open Height PivotBits Twin Setup History
variable {r n k D : ℕ} {p : Compiler} {A B : Tab ℚ r n} {w : Fin n → ℚ}

def Source (A B : Tab ℚ r n) (x : ℚ) := x ∈ enumerate A ++ enumerate B

def Rule (S : ℚ → Prop) (m : ℕ) (a : Instruction) (v : V) : Prop :=
  match a with
  | .kmul => Fraction S m v.fst.scalar ∨ Fraction S m v.snd.scalar
  | .kinv => Fraction S m v.scalar
  | _ => True

theorem project {x : ℚ} (h : Fraction (Source A B) k x) :
    WeightBits.Height x ((matrixBits A B+1)*k+(matrixBits A B+1)*k) := by
  obtain ⟨d,hd,hb,hs⟩ := matrix_common A B
  exact h.height hd hb hs

theorem Rule.local_bound {a : Instruction} {x : V} (h : Rule (Source A B) k a x) :
    History.Local ((matrixBits A B+1)*k+(matrixBits A B+1)*k) a x := by
  cases a <;> simp only [Rule,History.Local] at h ⊢ <;> try exact trivial
  case kmul => exact h.imp project project
  case kinv => exact project h

theorem source_tables (A B : Tab ℚ r n) :
    Table (syntaxGauge (Source A B)) (Matrix.of A) 1 ∧
    Table (syntaxGauge (Source A B)) (Matrix.of B) 1 := by
  constructor
  · refine ⟨1,one_ne_zero,Expression.one.pad,fun i j => ?_⟩
    rw [one_mul,Matrix.of_apply]
    exact Expression.input (List.mem_append_left _ (mem_enumerate A i j))
  · refine ⟨1,one_ne_zero,Expression.one.pad,fun i j => ?_⟩
    rw [one_mul,Matrix.of_apply]
    exact Expression.input (List.mem_append_right _ (mem_enumerate B i j))

def BoundedExpressions (p : Compiler) :=
  ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    ∀ a ∈ BodyHeight.trace p A B w ξ,
      Rule (Source A B) (M*(1+r+n)^e) a.1 a.2

theorem operands (h : BoundedExpressions p) : BodyHeight.FieldOperands p := by
  obtain ⟨M,e,h⟩ := h
  refine ⟨M+M,e+1,?_⟩
  intro r n A B w ξ a ha
  have ht := (h r n A B w ξ a ha).local_bound
  have hb : matrixBits A B+1 ≤ inputBits A B w := by unfold inputBits; omega
  have hs : 1+r+n ≤ inputBits A B w := by unfold inputBits; omega
  have hp := Nat.mul_le_mul hb (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hs e))
  have hx := (Nat.add_le_add hp hp).trans_eq
    (show _ = (M+M)*(inputBits A B w)^(e+1) by
      change inputBits A B w*(M*(inputBits A B w)^e) + inputBits A B w*(M*(inputBits A B w)^e) = _
      ring)
  obtain ⟨a,x⟩ := a
  cases a <;> simp only [History.Local] at ht ⊢ <;> try exact trivial
  case kmul => exact ht.imp (fun h => h.mono hx) (fun h => h.mono hx)
  case kinv => exact ht.mono hx

theorem criterion (h : SmallSetup p)
    (hs : ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M*(1+r+n)^e))
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (WeightBits.input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hl : BodyHeight.BoundedLevels p) (hf : BoundedExpressions p) : PolynomialBits p :=
  BodyHeight.criterion h hs ht hl (operands hf)

end WLMI.FieldHeight
