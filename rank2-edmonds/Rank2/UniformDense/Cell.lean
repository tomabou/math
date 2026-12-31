import Rank2.UniformDense.Fill
import Rank2.UniformDense.Loop
import Rank2.Dense.Pair

/-! Scalar and array primitives used by the two scans. The executable
definitions take an optional monitoring function, never a Gauge. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}

abbrev Grid (K : Type) (n p : ℕ) := Vector (Vector K p) n

def block (a : Grid K n p) : Block n p K :=
  Matrix.of fun i j => (a.get i).get j

abbrev Reader (K : Type) (n p : ℕ) := Fin n → Fin p → Run K

/-- A paid access per dimension: index register, load, then a result. -/
@[inline] def read (h : K → ℕ) (a : Grid K n p) (i : Fin n) (j : Fin p) : Run K :=
  let x := (a.get i).get j
  .step x (2+2+1) (h x)

@[inline] def load (h : K → ℕ) (a : Vector K n) (i : Fin n) : Run K :=
  let x := a.get i
  .step x (2+1) (h x)

@[inline] def zero (h : K → ℕ) : Run K := .step 0 2 (h 0)

inductive Binary where
  | mul
  | sub

def Binary.eval (o : Binary) (u v : K) : K :=
  match o with
  | .mul => u*v
  | .sub => u-v

def Binary.tag : Binary → Arith
  | .mul => .mul
  | .sub => .sub

/-- A binary arithmetic primitive, including two operands and a result
register. Used only for multiplication and subtraction. -/
@[inline] def binary (h : K → ℕ) (f : Binary) (x y : Run K) : Run K :=
  pass x fun u => pass y fun v =>
    let z := f.eval u v
    .step z (2+1+1) (max (h u) (max (h v) (h z)))

/-- A single inverse per nonempty slice. Zero test, branch and both
literal registers are paid, even when a pivot is guaranteed nonzero. -/
def invert [DecidableEq K] (h : K → ℕ) (x : Run K) : Run K :=
  pass x fun u =>
    if u = 0 then .step 0 5 (h 0)
    else
      let z := 1/u
      .step z (2+2+1+2+2) (max (h u) (max (h 0) (max (h 1) (h z))))

structure Reads (g : Gauge K) (a : Reader K n p) (A : Block n p K) (w b : ℕ) : Prop where
  entry : ∀ i j, Post (a i j) w b (fun x => x = A i j)
  low : Small g b A

variable {a a' : Reader K n p} {A : Block n p K} {h h' : K → ℕ}

theorem original (a : Grid K n p) (ha : Small g b (block a)) :
    Reads g (read (height g) a) (block a) 5 b :=
  ⟨fun i j => ⟨rfl,le_rfl,ha i j⟩,ha⟩

omit [Field K] in
theorem read_same (h h' : K → ℕ) (a : Grid K n p) (i : Fin n) (j : Fin p) :
    Same (read h a i j) (read h' a i j) := ⟨rfl,rfl⟩

theorem load_ok (a : Vector K n) (i : Fin n) {x : K} (ha : a.get i = x)
    (hl : height g x ≤ b) :
    Post (load (height g) a i) 3 b (fun z => z = x) := by
  subst x
  exact ⟨rfl,le_rfl,hl⟩

theorem binary_ok {x y : Run K} {u v : K} (hx : Post x w b (fun z => z=u))
    (hy : Post y w' b' (fun z => z=v)) (f : Binary) :
    Post (binary (height g) f x y) (w+w'+12)
      (max b (max b' (max (height g u) (max (height g v) (height g (f.eval u v))))))
      (fun z => z=f.eval u v) := by
  unfold binary
  apply Post.mono (w:=w+4+(w'+4+4)) _ (by omega) le_rfl
  apply hx.pass
  rintro _ rfl
  apply hy.pass
  rintro _ rfl
  exact ⟨rfl,le_rfl,le_rfl⟩

theorem binary_same {x x' y y' : Run K} (hx : Same x x') (hy : Same y y') (f : Binary) :
    Same (binary h f x y) (binary h' f x' y') :=
  hx.pass fun _ => hy.pass fun _ => ⟨rfl,rfl⟩

theorem binary_peak (h : K → ℕ) (o : Binary) (x y : Run K) :
    h x.val ≤ (binary h o x y).peak ∧ h y.val ≤ (binary h o x y).peak := by
  simp only [binary,pass,Run.step]
  omega

variable [DecidableEq K]

theorem invert_peak (h : K → ℕ) (x : Run K) (hx : x.val ≠ 0) :
    h 1 ≤ (invert h x).peak ∧ h x.val ≤ (invert h x).peak := by
  simp only [invert,pass,ite_eq_right hx,Run.step]
  omega


theorem invert_ok {x : Run K} {u : K} (hx : Post x w b (fun z => z=u))
    (hu : height g u ≤ b) :
    Post (invert (height g) x) (w+13) (b+4) (fun z => z=1/u) := by
  unfold invert
  apply Post.mono (w:=w+4+9) (b:=max b (b+4)) _ (by omega) (by omega)
  apply hx.pass
  rintro _ rfl
  have hz := height_zero g
  have ho := height_one g
  have hd := Forest.height_div ho hu
  split
  next e => exact ⟨by simp [e,Run.step],by change 5 ≤ 9;decide,by dsimp [Run.step];omega⟩
  exact ⟨rfl,le_rfl,by dsimp [Run.step];omega⟩

theorem invert_same {x x' : Run K} (hx : Same x x') :
    Same (invert h x) (invert h' x') := by
  unfold invert
  apply hx.pass
  intro u
  split <;> exact ⟨rfl,rfl⟩

end Rank2.UniformDense
