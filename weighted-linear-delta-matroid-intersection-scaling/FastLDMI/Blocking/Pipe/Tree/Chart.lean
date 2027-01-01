import FastLDMI.Blocking.Pipe.Tree.Stored

/-! Chronological groups, ordered with gaps between reservations. -/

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

def sites (l : List (Group N K)) := l.map Group.site

def bands (l : List (Group N K)) := l.map Group.band

def mass (l : List (Group N K)) := (l.map Group.size).sum

@[simp] theorem mass_nil : mass ([] : List (Group N K)) = 0 := rfl

@[simp] theorem mass_cons : mass (X::ll) = X.size + mass ll := by simp [mass]

@[simp] theorem mass_app : mass (ll++rr) = mass ll + mass rr := by simp [mass]

structure Placed (lo hi : ℕ) (l : List (Group N K)) : Prop where
  proper : lo ≤ hi
  limits : ∀ X ∈ l, lo ≤ X.base ∧ X.bound ≤ hi
  ordered : l.Pairwise fun X Y => X.bound ≤ Y.base

theorem Placed.nil (w : lo ≤ hi) : Placed lo hi ([] : List (Group N K)) :=
  ⟨w,by simp,.nil⟩

theorem Placed.single (u : lo ≤ X.base) (w : X.bound ≤ hi) : Placed lo hi [X] :=
  ⟨u.trans (X.positive.le.trans w),by simpa using And.intro u w,by simp⟩

theorem Placed.widen (y : Placed lo hi ll) (a : b ≤ lo) (v : hi ≤ c) :
    Placed b c ll :=
  ⟨a.trans (y.proper.trans v),fun _ h =>
    ⟨a.trans (y.limits _ h).1,(y.limits _ h).2.trans v⟩,y.ordered⟩

theorem Placed.append (y : Placed lo hi ll) (w : Placed hi c rr) :
    Placed lo c (ll++rr) := by
  refine ⟨y.proper.trans w.proper,?_,List.pairwise_append.mpr ⟨y.ordered,w.ordered,?_⟩⟩
  · intro X m
    rcases List.mem_append.mp m with n|n
    · exact (y.widen le_rfl w.proper).limits _ n
    · exact (w.widen y.proper le_rfl).limits _ n
  exact fun _ u _ v => (y.limits _ u).2.trans (w.limits _ v).1

end
end FastLDMI.Blocking.Tree
