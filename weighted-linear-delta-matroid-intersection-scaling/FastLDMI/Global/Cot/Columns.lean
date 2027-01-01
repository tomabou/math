import FastLDMI.Global.Cot.Patch

/-! # Applying the transpose without a full transpose operation -/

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


def side (i j : W) (s : Duo K) (y : W → K) := do
  let a ← ref s.a
  let b ← ref s.b
  let c ← ref s.c
  let d ← ref s.d
  let u ← combine a b y i j
  let v ← combine c d y i j
  let z ← put y j v
  put z i u

theorem side_time (i j : W) (s : Duo K) (y : W → K) : (side i j s y).time = 57 := rfl

def columns (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) := do
  let m ← tab ω fun k => do
    let y ← Pulse.read A k
    side i j s y
  ref (Matrix.of m)

theorem columns_val (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) :
    (columns ω i j s A).val = (paint i j s Aᵀ)ᵀ := by
  ext k r
  by_cases z : r = i
  · subst r
    simp [columns,tab_val,side,combine,linear_val,Pulse.read,Pulse.put,first]
  by_cases t : r = j
  · subst r
    simp [columns,tab_val,side,combine,linear_val,Pulse.read,Pulse.put,z,second (Ne.symm z)]
  rw [transpose_apply,other z t]
  simp [columns,tab_val,side,Pulse.read,Pulse.put,z,t]

theorem columns_time (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) :
    (columns ω i j s A).time ≤ 6+ω.len*65 := by
  unfold columns
  rw [bind_time,ref_time]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (tab_le _ (n:=61) (fun _ => le_rfl)) 1) 1)
  omega

def applyBlock (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) := do
  let x ← patch ω i j s A
  columns ω i j s x

theorem apply_ok (ω : Axis W) (i j : W) (s : Duo K) (A : Matrix W W K) :
    (applyBlock ω i j s A).Ensures (· = exchange i j s A) (36+ω.len*127) := by
  constructor
  · rw [applyBlock,bind_val,columns_val,patch_val];rfl
  rw [applyBlock,bind_time]
  have := patch_time ω i j s A
  have := columns_time ω i j s (patch ω i j s A).val
  omega

end
end FastLDMI.Global.Cot
