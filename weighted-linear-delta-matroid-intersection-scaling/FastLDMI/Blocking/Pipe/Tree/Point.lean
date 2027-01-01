import FastLDMI.Blocking.Pipe.Tree.Meaning

/-! Slot numbering is independent of the numerical matrix and remains valid after every pivot. -/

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

def lookup (X : Group N K) (i : Fin N) : Option (Fin X.circuit.width) :=
  if h : X.stamp ≤ i.val ∧ i.val < X.bound then
    some (Fin.rev ⟨i.val-X.stamp,by unfold stamp at *; unfold bound size at h;omega⟩)
  else none

def vector (X : Group N K) (i : Fin N) :=
  (X.lookup i).elim X.site.base X.book.arm

def chosen (X : Group N K) (i : Fin N) :=
  (X.lookup i).elim ∅ X.book.pick

def query (X : Group N K) (i : Fin N) :=
  (X.lookup i).elim X.site.pivot X.address

theorem known (e : X.bound ≤ N) (j : Fin X.circuit.width) :
    X.lookup (X.pos j) = some j := by
  have u : X.pos j ∈ X.band.via := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  rw [lookup,dif_pos ((via e _).mp u)]
  congr 1
  conv_rhs => rw [←Fin.rev_rev j]
  congr 1
  apply Fin.ext
  simp [pos_val e]

theorem unknown (X : Group N K) : X.lookup X.cap = none := by
  rw [lookup,dif_neg]
  intro u
  have h : X.base < N := by
    have := X.cap.isLt
    unfold stamp at u;omega
  have e := X.index_val h
  change X.cap.val = _ at e
  unfold stamp at u
  omega

theorem placed (e : X.bound ≤ N) : TF.Place X.book X.vector X.chosen X.band X.pos := by
  refine ⟨order e,?_,sep e,?_,?_,?_⟩
  · simp [band]
  · simp [band,vector,unknown]
  · intro i;simp [vector,known e]
  intro i;simp [chosen,known e]

end Group

end
end FastLDMI.Blocking.Tree
