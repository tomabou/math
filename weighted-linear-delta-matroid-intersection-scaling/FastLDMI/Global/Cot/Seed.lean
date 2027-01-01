import FastLDMI.Global.Cot.Columns

/-! # Point and two-axis leaf records -/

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


def seed (C : Finset V) (h : V) (q : V → ℤ) (X : Matrix V V K) : Info V K where
  price := q
  height i := if i = h then 0 else 1
  output i := if i = h then ∅ else C
  physical := X
  transform := 1
  grade := 1

theorem start (y : ∀ i ∈ C, ∀ j ∉ C, F i j = 0)
    (v : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
        F.submatrix e e * (B.submatrix e e)ᵀ = 1) :
    Sprout (inside C) h q B (seed C h q F) := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,?_,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,v⟩
  · intro i p j r
    have ne : i ≠ j := fun e => r (e ▸ p)
    simp only [seed,Matrix.one_apply,if_neg ne,y _ p _ r,and_true]
    split
    · exact notMem_empty _
    exact r
  intro i j _ p
  by_cases y : i = h <;> simp [seed,y,show j ∈ C from p]

theorem single_seed (K : Type) [Field K] [DecidableEq K] (C : Finset V) (h : V) (q : V → ℤ) :
    Sprout (inside C) h q (1 : Matrix V V K) (seed C h q 1) := by
  apply start
  · intro i p j r
    simp [Matrix.one_apply,show i ≠ j from fun e => r (e ▸ p)]
  intro U _ _ e z
  have w : (1 : Matrix V V K).submatrix e e = 1 := by
    ext; simp [Matrix.one_apply,z.inj.eq_iff]
  rw [w,transpose_one,one_mul]

def live (d : Depot.Grid V W) (F : Matrix W V K) :=
  Matrix.of fun i => F (d.real i)

def rise (d : Depot.Grid V W) (P : Input V K) (h : V) (F : Matrix V V K) (X : Matrix W V K) :=
  paint (d.real h) (d.real (P.mate h)) (lift F h (P.mate h)) X

def fall (d : Depot.Grid V W) (P : Input V K) (h : V) (F : Matrix V V K) (X : Matrix W V K) :=
  paint (d.real h) (d.real (P.mate h)) (lower F h (P.mate h)) X

end
end FastLDMI.Global.Cot
