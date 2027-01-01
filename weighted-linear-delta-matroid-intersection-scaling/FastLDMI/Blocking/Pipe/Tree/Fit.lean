import FastLDMI.Blocking.Pipe.Tree.Outfit

/-! Building one candidate engine. The sparse zone list is also installed as an array of bits. -/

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

def equip (axis : Axis (Fin N)) (W : Zone N K) (b : ℕ) (e : TF.Engine (Fin N) K)
    (z : Physical N K) :=
  let mask := writeSet (Coordinates.order axis W.zone)
  let X : Group N K := ⟨{W with zone := mask.value},e,b⟩
  let table := X.draw z
  Result.mk (X,table.value)
    (fields 3+callWith 1+mask.cost+produce 3+produce 3+callWith 3+table.cost+produce 2)

theorem equip_eq (axis : Axis (Fin N)) (W : Zone N K) (b : ℕ) (e : TF.Engine (Fin N) K)
    (z : Physical N K) :
    (equip axis W b e z).value = (⟨W,e,b⟩,(draw ⟨W,e,b⟩ z).value) := by
  have h : (Coordinates.order axis W.zone).toFinset = W.zone := by
    ext;simp [Coordinates.mem_order]
  simp [equip,writeSet_value,h]

def engineCost (k : ℕ) := TF.prep (DNS.budget k) k + 3*TF.rate k + 800

abbrev BuildOne (axis : Axis (Fin N)) (g : Fin N → Fin N) (B : Sq K N) (k : ℕ) :=
  TF.Build TF.standardOrder B (DNS.splitter axis g B k)

theorem build_suits (n : N ≤ 2^k) (c : Arms.Clean g B X.site.zone)
    (a : X.site.Active g B) (e : BuildOne axis g B k X.site X.circuit t) :
    X.Suits g B k ∧ t ≤ TF.prep (DNS.budget k) k * X.size^2 := by
  obtain ⟨u,_,F,h,v⟩ := (DNS.solve axis c a (by simpa using n)).2 _ _ e
  have f : X.Suits g B k := suits_of v h (e.unique (DNS.determined _ _ _ _))
  exact ⟨f,f.size.symm ▸ u⟩

end
end FastLDMI.Blocking.Tree
