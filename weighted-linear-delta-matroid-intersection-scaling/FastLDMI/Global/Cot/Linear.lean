import FastLDMI.Global.Cot.Duo

/-! # Reading the two by two factor of a leaf -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {i₁ i₂ : W}

variable {phase : Bool} {s₀ : Duo K} {A₀ A₁ : Matrix W W K}


def chosen (phase : Bool) (F : Matrix V V K) (i j : V) :=
  if phase then lift F i j else lower F i j

def tuple (a b c d : K) := do
  let _ ← ref a
  let _ ← ref b
  let _ ← ref c
  let _ ← ref d
  ref (Duo.mk a b c d)

def coefficients (phase : Bool) (F : Matrix V V K) (i j : V) := do
  let a ← Pulse.cell F i i
  let b ← Pulse.cell F j i
  let c ← Pulse.cell F i j
  let d ← Pulse.cell F j j
  test phase
    (fun _ => do
      let x ← fmul a d
      let y ← fmul c b
      let m ← fsub x y
      let z ← finv m
      let b' ← fneg b
      let c' ← fneg c
      let u ← fmul d z
      let v ← fmul b' z
      let w ← fmul c' z
      let t ← fmul a z
      tuple u v w t)
    (fun _ => tuple a b c d)

theorem coefficients_val (phase : Bool) (F : Matrix V V K) (i j : V) :
    (coefficients phase F i j).val = chosen phase F i j := by
  cases phase <;> simp [coefficients,tuple,chosen,lift,lower,test_val,finv_val,
    disc,div_eq_mul_inv,fneg,fmul,fsub]

theorem coefficients_time (phase : Bool) (F : Matrix V V K) (i j : V) :
    (coefficients phase F i j).time ≤ 100 := by
  have r := finv_le (disc F i j)
  simp only [coefficients,tuple,bind_time,ref_time,cell_time,cell_val,test_time,fneg,fmul,fsub,
    bind_val]
  cases phase <;> simp [disc] at * <;> omega

def linear (a b x y : K) := do
  let u ← fmul a x
  let v ← fmul b y
  fadd u v

theorem linear_val (a b x y : K) : (linear a b x y).val = a*x+b*y := rfl
theorem linear_time (a b x y : K) : (linear a b x y).time = 11 := rfl

end
end FastLDMI.Global.Cot
