import FastLDMI.Blocking.Pipe.Tree.Requested

/-! Reading the sparse physical arm realization. The uniqueness proof is the invariant of a built engine. -/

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

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

def fetchWork (t : ℕ) :=
  fields 2+fields 3+fields 2+4*test1+9*arith1+readNode 1+callWith 2+t+produce 1

inductive FetchArm (a : RequestArm N K) : List (Fin N) → ℕ → Prop
  | run {v xs t} : TF.Unique a.group.circuit →
      a.group.lookup a.key = some v →
      a.group.circuit.fetch v.val xs t →
      FetchArm a xs (fetchWork t)

theorem FetchArm.same (a : FetchArm a₀ xs t) (b : FetchArm a₀ ys n) :
    xs = ys ∧ t = n := by
  cases a with
  | run u x r =>
    cases b with
    | run _ y q =>
      obtain rfl := Option.some.inj (x.symm.trans y)
      obtain ⟨rfl,rfl⟩ := u r q
      exact ⟨rfl,rfl⟩

theorem fetch_arm (a : a₀.group.Suits g A k) (x : a₀.key ∈ a₀.group.band.via)
    (y : a₀.group.bound ≤ N) :
    ∃ xs t, FetchArm a₀ xs t ∧ xs.toFinset = a₀.group.chosen a₀.key ∧ xs.length ≤ N ∧
      t ≤ TF.rate k * a₀.group.size^2 + 100 := by
  obtain ⟨i,_,h⟩ := mem_image.mp x
  have e := Group.known y i
  rw [h] at e
  obtain ⟨xs,t,d⟩ := a.good.exists_fetch i
  obtain ⟨m,u,z⟩ := a.good.fetch_spec i xs t d
  refine ⟨_,_,.run a.unique e d,?_,?_,?_⟩
  · rw [Group.chosen,e];exact u
  · rw [← List.toFinset_card_of_nodup m];simpa using card_le_univ xs.toFinset
  unfold fetchWork Group.size
  scalar_charges

end
end FastLDMI.Blocking.Tree
