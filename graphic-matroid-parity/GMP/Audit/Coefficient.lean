import GMP.Execution.Scalar
import GMP.Queries.Bounds.Sizes
import GMP.Queries.Bridge.Open
import GMP.Queries.Levels.Bits

/-!
# Preparing the fixed coefficient for occurrence addresses

The actual initialization multiplies by a graph-independent index
constant. This alternative computes the same value from small literals
in the scalar language. Its cost is independent of both input sizes.
-/

namespace GMP.Audit.Coefficient

open GMP.Execution GMP.Queries

abbrev K := ZMod 2

/-- State consists of the bound and the accumulated coefficient. -/
def step : Code K (ℕ × ℕ × ℕ) (ℕ × ℕ) :=
  .bind (.idx .mul (.lit .index 4) (.snd (.snd .arg)))
    (.bind (.idx .add (.lit .index 2) (.snd .arg))
      (.value (.split (.comp .fst (.comp .snd .fst)) .arg)))

def build : Code K ℕ ℕ :=
  .input (.save .index (.lit .index 0))
    (.output (.loop (.fst .arg) step) .snd)

private theorem scan (n j b : ℕ) :
    let z := repeatFrom step.eval n j (b,Marks.capacity 1 j)
    z.1 = (b,Marks.capacity 1 (j+n)) ∧ z.2.length = 6*n+1 := by
  induction n generalizing j with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have next : step.eval (j,b,Marks.capacity 1 j) =
        ((b,Marks.capacity 1 (j+1)),[.arithmetic,.assign,.arithmetic,.assign]) := rfl
    obtain ⟨val,len⟩ := ih (j+1)
    simp only [repeatFrom,next,val,List.length_append,List.length_cons,List.length_nil,len,
      show j+(n+1) = j+1+n by omega]
    exact ⟨trivial,by omega⟩

theorem build_spec (d : ℕ) :
    erase (build.eval d) = (Marks.capacity 1 d,6*d+1) := by
  obtain ⟨val,len⟩ := scan d 0 d
  rw [Nat.zero_add] at val
  exact Prod.ext (congrArg Prod.snd val) len

def multiply : Code K (ℕ × ℕ) ℕ :=
  .invoke .index (.snd .arg) build
    (.observe (.idx .mul (.fst (.fst .arg)) (.snd .arg)))

theorem multiply_spec (m d : ℕ) :
    erase (multiply.eval (m,d)) = ((Bridge.times d m).1,6*d+3) := by
  rw [multiply,Code.eval,erase_join,build_spec]
  rfl

/-- The fixed depth is formed by two multiplications. -/
def prepared : Code K ℕ ℕ :=
  .bind (.bind (.idx .mul (.lit .index 32) (.lit .index 22))
    (.idx .mul (.lit .index 256) (.snd .arg))) multiply

theorem prepared_spec (m : ℕ) :
    erase (prepared.eval m) =
      ((Bridge.times (Levels.digits Bounds.exponent) m).1,1081351) := by
  rw [prepared,Code.eval,erase_join]
  change Cost.bind (Levels.digits Bounds.exponent,3)
      (fun d => erase (multiply.eval (m,d))) = _
  simp only [multiply_spec,Cost.bind]
  rfl

theorem bits (d : ℕ) :
    2^(2*d+1) ≤ Marks.capacity 1 (d+1) ∧ Marks.capacity 1 (d+1) < 2^(2*(d+1)) := by
  constructor
  · induction d with
    | zero => decide
    | succ d ih =>
      rw [show 2*(d+1)+1 = 2*d+1+2 by omega,pow_add,Marks.capacity]
      norm_num
      omega
  have h := Levels.factor_bound (d+1)
  rw [Levels.factor,pow_succ] at h
  omega

/-- The coefficient has exactly 360448 binary digits. -/
theorem depth_bits :
    2^360447 ≤ Marks.capacity 1 (Levels.digits Bounds.exponent) ∧
      Marks.capacity 1 (Levels.digits Bounds.exponent) < 2^360448 :=
  by
    have h := bits 180223
    rw [show 2*180223+1 = (360447 : ℕ) by rfl,
      show 2*(180223+1) = (360448 : ℕ) by rfl,
      show 180223+1 = Levels.digits Bounds.exponent by rfl] at h
    exact h

#guard erase (build.eval 0) == (0,1)
#guard erase (build.eval 3) == (42,19)

end GMP.Audit.Coefficient
