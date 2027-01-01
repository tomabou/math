import FastLDMI.Blocking.Pipe.Tree.CommitPrefix

/-! Sequential membership tests on exactly one interval, using the explicit mask. -/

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

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

namespace Group

def scanVia (X : Group N K) (P : Finset (Fin N)) : ℕ → Result (Option (Fin N))
  | 0 => ⟨none,test1+formNode 0+produce 1⟩
  | j+1 =>
    let i := X.index (X.stamp+j)
    let c := test1+arith1+fields 3+2*arith1+test1+fetch1+test1
    if i ∈ P then ⟨some i,c+formNode 1+produce 1⟩
    else
      let y := X.scanVia P j
      ⟨y.value,c+callWith 3+y.cost+produce 1⟩

def probe (X : Group N K) (P : Finset (Fin N)) :=
  let y := X.scanVia P X.circuit.width
  Result.mk y.value (fields 3+fields 2+callWith 3+y.cost+produce 1)

theorem scanVia_time (X : Group N K) (P : Finset (Fin N)) (t : ℕ) :
    (X.scanVia P t).cost ≤ 32*t+8 := by
  induction t with
  | zero => simp only [scanVia];scalar_charges
  | succ t ih => simp only [scanVia];split <;> scalar_charges

theorem probe_time (X : Group N K) (P : Finset (Fin N)) :
    (X.probe P).cost ≤ 40*X.size := by
  have h := scanVia_time X P X.circuit.width
  simp only [probe,Group.size]
  scalar_charges

theorem scanVia_some (h : (X.scanVia P n).value = some u) :
    ∃ j < n, u = X.index (X.stamp+j) ∧ u ∈ P := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [scanVia] at h
    split at h
    · next t =>
      obtain rfl := Option.some.inj h
      exact ⟨n,Nat.lt_succ_self _,rfl,t⟩
    obtain ⟨j,w,e,v⟩ := ih h
    exact ⟨j,Nat.lt_succ_of_lt w,e,v⟩

end Group

end
end FastLDMI.Blocking.Tree
