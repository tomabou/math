import FastLDMI.Blocking.Pipe.Tree.SparseSet

/-! The balanced expansion routine. It only needs an interior-matching scratch matrix. -/

namespace FastLDMI.Blocking.Tree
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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

def expandWork (axis : Axis (Fin N)) (S : Finset (Fin N)) (m t : ℕ) :=
  fields 1+callWith 2+(enumerate S axis.indices).cost+callWith 6+m+
  callWith 7+t+produce 3

def expense (k : ℕ) := engineCost k + 7*DNS.rate k + 300

inductive Expand (axis : Axis (Fin N)) (g : Fin N → Fin N) (B : Sq K N) (k : ℕ)
    (S : Finset (Fin N)) (b : ℕ) (z₀ : Physical N K) :
    List (Group N K) → ℕ → Physical N K → ℕ → Prop
  | run {D m ll c z₁ t} :
      (enumerate S axis.indices).value = Coordinates.order axis S →
      DNS.Fresh axis g B k S D m → Install axis g B k D b z₀ ll c z₁ t →
      Expand axis g B k S b z₀ ll c z₁ (expandWork axis S m t)

theorem Expand.same (h : Expand axis g B k S b z₀ ll c z₁ m)
    (e : Expand axis g B k S b z₀ rr n z₂ j) : ll = rr ∧ c = n ∧ z₁ = z₂ ∧ m = j := by
  cases h with
  | run _ y a =>
    cases e with
    | run _ w r =>
      obtain ⟨rfl,rfl⟩ := y.same w
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.same r
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem expandTime (axis : Axis (Fin N))
    (u : t ≤ engineCost k*(N+1)*S.card + nullWork)
    (a : m ≤ 7*DNS.rate k*S.card^2+10) :
    expandWork axis S m t ≤ expense k * (N+1) * (S.card+1) := by
  have h : S.card ≤ N+1 := Nat.le_succ_of_le (by simpa using card_le_univ S)
  have w := Nat.mul_le_mul_left (7*DNS.rate k) (Nat.mul_le_mul_right S.card h)
  have i := enumerate_time axis S
  rw [pow_two] at a
  unfold expense
  suffices m + t + 32*N + 100 ≤ (engineCost k + 7*DNS.rate k + 300) * (N+1) * (S.card+1) by
    unfold expandWork
    scalar_charges
  rw [show nullWork = 8 by decide] at u
  ring_nf at u a w ⊢
  omega

end
end FastLDMI.Blocking.Tree
