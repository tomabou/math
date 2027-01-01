import FastLDMI.Global.Vault.Emit

/-! # Two rows of a physical basis change -/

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


structure Duo (K : Type) where
  a : K
  b : K
  c : K
  d : K

def lift (L : Matrix V V K) (i j : V) : Duo K :=
  ⟨L j j / disc L i j,-L j i / disc L i j,-L i j / disc L i j,L i i / disc L i j⟩

def lower (L : Matrix V V K) (i j : V) : Duo K :=
  ⟨L i i,L j i,L i j,L j j⟩

def paint (i j : W) (s : Duo K) (A : Matrix W U K) :=
  Matrix.of (Function.update (Function.update (fun k => A k) j
    (fun r => s.c*A i r + s.d*A j r)) i (fun r => s.a*A i r + s.b*A j r))

theorem first (i j : W) (s : Duo K) (A : Matrix W U K) (r : U) :
    paint i j s A i r = s.a*A i r + s.b*A j r := by simp [paint]

theorem second (w : i₁ ≠ i₂) (s : Duo K) (A : Matrix W U K) (r : U) :
    paint i₁ i₂ s A i₂ r = s.c*A i₁ r + s.d*A i₂ r := by simp [paint,w.symm]

theorem other (w : r₀ ≠ i₁) (t : r₀ ≠ i₂) (s : Duo K) (A : Matrix W U K) :
    paint i₁ i₂ s A r₀ = A r₀ := by funext; simp [paint,w,t]

theorem right (i j : W) (s : Duo K) (A : Matrix W U K) (B : Matrix U V K) :
    paint i j s (A*B) = paint i j s A * B := by
  ext k n
  by_cases w : k = i
  · subst k
    simp only [mul_apply,first,mul_sum,add_mul,sum_add_distrib,mul_assoc]
  by_cases t : k = j
  · subst k
    simp only [mul_apply,second (Ne.symm w),mul_sum,add_mul,sum_add_distrib,mul_assoc]
  rw [other w t,mul_apply,mul_apply,other w t]

def exchange (i j : W) (s : Duo K) (A : Matrix W W K) :=
  (paint i j s (paint i j s A)ᵀ)ᵀ

theorem table (i j : W) (s : Duo K) (A : Matrix W V K) (B : Matrix V V K) :
    exchange i j s (Tape.table A B) = Tape.table (paint i j s A) B := by
  simp only [exchange,Tape.table,right,transpose_mul,transpose_transpose]

theorem transposed (i j : W) (s : Duo K) (A : Matrix W V K) (B : Matrix V V K) :
    exchange i j s (Tape.table A B)ᵀ = (Tape.table (paint i j s A) B)ᵀ := by
  have k (F : Matrix W V K) : (Tape.table F B)ᵀ = Tape.table F Bᵀ := by
    simp [Tape.table,Matrix.mul_assoc]
  rw [k,k,table]

end
end FastLDMI.Global.Cot
