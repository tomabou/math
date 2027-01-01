import FastLDMI.Blocking.Pipe.Tier.Drops

/-! The quotient kills the processed prefix and preserves every row annihilating that prefix. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}


namespace Sweep
open Matrix
variable {B : Rect K k N} {A : Rect K N k} {H D G E : Sq K k}
  {i j : Fin N} {p : Fin k} {v : Fin k → K}
  {R : MM.Schur.Report K k k}

def slice (B : Rect K k N) (m : ℕ) : Sq K k :=
  Matrix.of fun i j => if h : m + j.val < N then B i ⟨m+j.val,h⟩ else 0

theorem on_slice (h : m+p.val < N) :
    (slice B m).col p = B.col ⟨_,h⟩ := by
  ext j; simp [Matrix.col,slice,h]

theorem off_slice (h : N ≤ m+p.val) :
    (slice B m).col p = 0 := by
  ext j; simp [Matrix.col,slice,not_lt.mpr h]

theorem column (H D : Sq K k) (p : Fin k) :
    (H*D).col p = H *ᵥ D.col p := rfl

structure Quotient (B : Rect K k N) (H : Sq K k) (m : ℕ) : Prop where
  vanish : ∀ j : Fin N, j.val < m → H *ᵥ B.col j = 0
  preserve : ∀ v : Fin k → K, (∀ j : Fin N, j.val < m → v ⬝ᵥ B.col j = 0) → v ᵥ* H = v

theorem initial (B : Rect K k N) : Quotient B 1 0 :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun v _ => Matrix.vecMul_one v⟩

theorem Quotient.advance (e : Quotient B H m) (x : MM.Schur.Profile (H*slice B m) G) :
    Quotient B (peel H (H*slice B m) G) (m+k) := by
  constructor
  · intro i h
    rw [peel,sub_mulVec,←Matrix.mul_assoc _ G,←mulVec_mulVec]
    by_cases t : i.val < m
    · rw [e.vanish i t,mulVec_zero,sub_zero]
    let p : Fin k := ⟨i.val-m,by omega⟩
    have u : m+p.val = i.val := Nat.add_sub_cancel' (by omega)
    have s := on_slice (B:=B) (m:=m) (p:=p) (u.trans_lt i.isLt)
    rw [show (⟨_,u.trans_lt i.isLt⟩ : Fin N) = i from Fin.ext u] at s
    rw [←s,←column,←column,x.original,sub_self]
  intro v h
  have u := e.preserve v (fun j r => h j (by omega))
  have c : v ᵥ* slice B m = 0 := by
    ext j
    change v ⬝ᵥ (slice B m).col j = 0
    by_cases t : m+j.val < N
    · rw [on_slice t,h _ (show m+j.val < m+k by omega)]
    rw [off_slice (le_of_not_gt t),dotProduct_zero]
  rw [peel,vecMul_sub,←vecMul_vecMul,←vecMul_vecMul,←vecMul_vecMul,u,c,zero_vecMul,zero_vecMul,sub_zero]

end Sweep

end
end FastLDMI.Blocking.Tree.Tier
