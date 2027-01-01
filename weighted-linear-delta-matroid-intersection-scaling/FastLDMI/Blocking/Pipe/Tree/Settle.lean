import FastLDMI.Blocking.Pipe.Tree.Point

/-! A group's reflected columns stay in their own interval or at the original distinguished coordinate. -/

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

namespace Group

def Originals (z : Physical N K) (p : ℕ) := ∀ i : Fin N, i.val < p → Patch.pure z i

def Stored (X : Group N K) (z : Physical N K) :=
  ∀ j ∈ X.band.full, z.Holds (X.query j) (X.vector j)

def Support (X : Group N K) (p : ℕ) := ∀ i ∈ X.site.zone, i.val < p

theorem on_cap (p : Patch.pure z₀ X.site.pivot) :
    z₀.Holds (X.query X.cap) (X.vector X.cap) := by
  simp only [query,vector,unknown,Option.elim_none]
  intro i
  simpa [Arms.Site.base,Star.unitVec,Pi.single_apply] using p i

theorem address_le (e : X.bound ≤ N) (h : X.Support X.base)
    (g : X.Suits g A k) (m : u ∈ X.band.full) : (X.query u).val < X.bound := by
  rcases mem_insert.mp m with r|r
  · change u = X.cap at r
    rw [r,query,unknown]
    exact lt_trans (h _ g.flag.active.mem) X.positive
  obtain ⟨i,_,rfl⟩ := mem_image.mp r
  rw [query,known e]
  change (X.address i).val < _
  rw [address_val e];unfold stamp bound size;omega

theorem through (s : X.Stored z₀) (r : z₀.Represents A) (m : u ∈ X.band.full) :
    z₀.table.value v (X.query u) = A v ⬝ᵥ X.vector u :=
  r.real (s u m) _

end Group

end
end FastLDMI.Blocking.Tree
