import FastLDMI.Global.Cot.Linear

/-! # Bounded application of a two-row operation -/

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


def combine (a b : K) (x : W → K) (i j : W) := do
  let y ← Pulse.read x i
  let z ← Pulse.read x j
  linear a b y z

theorem combine_time (a b : K) (x : W → K) (i j : W) :
    (combine a b x i j).time = 19 := rfl

def row (ω : Axis W) (i j : W) (a b : K) (A : Matrix W W K) :=
  tab ω fun k => do
    let y ← Pulse.cell A i k
    let z ← Pulse.cell A j k
    linear a b y z

theorem row_val (ω : Axis W) (i j : W) (a b : K) (A : Matrix W W K) :
    (row ω i j a b A).val = fun k => a*A i k+b*A j k := rfl
theorem row_time (ω : Axis W) (i j : W) (a b : K) (A : Matrix W W K) :
    (row ω i j a b A).time ≤ 4+ω.len*31 := tab_le ω (n:=27) (fun _ => le_rfl)

def patch (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) := do
  let a ← ref s.a
  let b ← ref s.b
  let c ← ref s.c
  let d ← ref s.d
  let u ← row ω i j a b A
  let v ← row ω i j c d A
  let z ← put A j v
  let y ← put z i u
  ref (Matrix.of y)

theorem patch_val (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) :
    (patch ω i j s A).val = paint i j s A := rfl
theorem patch_time (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) :
    (patch ω i j s A).time ≤ 29+ω.len*62 := by
  simp only [patch,bind_time,ref_time,ref_val,Pulse.put]
  have := row_time ω i j s.a s.b A
  have := row_time ω i j s.c s.d A
  omega

end
end FastLDMI.Global.Cot
