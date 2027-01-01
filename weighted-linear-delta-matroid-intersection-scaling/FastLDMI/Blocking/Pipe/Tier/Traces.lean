import FastLDMI.Blocking.Pipe.Tier.Quotient

/-! Each recorded direction is tagged by a column. Its recovery coefficient vanishes on all earlier columns. -/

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

structure Spot (N k : ℕ) (K : Type) where
  pos : Fin N
  dir : Fin k → K
  back : Fin k → K

def Safe (B : Rect K k N) (x : Spot N k K) :=
  (∀ j, j < x.pos → x.back ⬝ᵥ B.col j = 0) ∧
    ∀ v, (∀ j, j < x.pos → v ⬝ᵥ B.col j = 0) → v ⬝ᵥ x.dir = v ⬝ᵥ B.col x.pos

def spot (E D : Sq K k) (w : m+p.val < N) : Spot N k K :=
  ⟨⟨_,w⟩,E.col p,D p⟩

theorem good (e : Quotient B H m) (x : MM.Schur.Profile (H*slice B m) G)
    (w : m+p.val < N) : Safe B (spot (H*slice B m) (G*H) w) := by
  constructor
  · intro j t
    change j.val < m+p.val at t
    change ((G*H) *ᵥ B.col j) p = 0
    rw [←mulVec_mulVec]
    by_cases h : j.val < m
    · rw [e.vanish _ h,mulVec_zero];rfl
    let i : Fin k := ⟨j.val-m,by omega⟩
    have l : i < p := by change j.val-m < p.val;omega
    have b := x.cols.tri i p l
    rw [←Matrix.transpose_mul] at b
    have u : m+i.val = j.val := Nat.add_sub_cancel' (by omega)
    have s := on_slice (B:=B) (m:=m) (p:=i) (u.trans_lt j.isLt)
    rw [show (⟨_,u.trans_lt j.isLt⟩ : Fin N) = j from Fin.ext u] at s
    rw [←s,←column,←column]
    exact b
  intro v t
  have y := e.preserve v (fun j h => t j (show j.val < m+p.val by omega))
  change v ⬝ᵥ (H*slice B m).col p = v ⬝ᵥ B.col ⟨_,w⟩
  rw [column,on_slice w,dotProduct_mulVec,y]

def expansion (xs : List (Spot N k K)) (v y : Fin k → K) :=
  (xs.map fun x => (v ⬝ᵥ x.dir) * (x.back ⬝ᵥ y)).sum

structure Exact (B : Rect K k N) (H : Sq K k) (m : ℕ) (xs : List (Spot N k K)) : Prop where
  short : xs.length ≤ H.rank
  unique : (xs.map Spot.pos).Nodup
  later : ∀ x ∈ xs, m ≤ x.pos.val
  safe : ∀ x ∈ xs, Safe B x
  evaluate : ∀ v j, expansion xs v (B.col j) = v ⬝ᵥ H *ᵥ B.col j


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
