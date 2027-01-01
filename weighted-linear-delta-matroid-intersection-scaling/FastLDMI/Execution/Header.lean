import FastLDMI.Execution.Spine
import FastLDMI.Blocking.Pipe.Tree.Fit

/-! # The two coordinates used by the leaf instruction

The ordered list carried by a site and the bit table installed from it
have separate uses. Keep the old site and its list pointer when building
the bit table. Recovering the endpoints of a two-row site then reads two
cons cells. The only occurrence of `Coordinates.order` in the interface
is the specification of the stored list. -/

namespace FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Arms Arms.Dag Finset Control Numeric Numeric.Power
open MM (Result)
open MM.Schur (Sq)
noncomputable section

variable {K : Type} {N k b t m quota acc : ℕ} {X : Group N K}
  {ll rr : List (Group N K)} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S P : Finset (Fin N)} {u v i j : Fin N}
  {s : Stack N K} {f : Forecast N K}

structure SiteRef (N : ℕ) (K : Type) where
  site : Zone N K
  rows : List (Fin N)

structure Header (N : ℕ) (K : Type) where
  data : SiteRef N K
  mask : Finset (Fin N)
  engine : TF.Engine (Fin N) K
  first : ℕ

def Header.view (x : Header N K) : Group N K :=
  ⟨{x.data.site with zone := x.mask},x.engine,x.first⟩

def SiteRef.Valid (a : SiteRef N K) (axis : Axis (Fin N)) :=
  a.rows = Coordinates.order axis a.site.zone

def Header.Valid (x : Header N K) (axis : Axis (Fin N)) :=
  x.data.rows = Coordinates.order axis x.view.site.zone

def readPair : List (Fin N) → Option (Fin N × Fin N)
  | i::j::_ => some (i,j)
  | _ => none

theorem readPair_spec (xs : List (Fin N)) (h : xs.length ≤ 2) :
    readPair xs = some (u,v) ↔ xs = [u,v] := by
  cases xs with
  | nil => simp [readPair]
  | cons i xs =>
    cases xs with
    | nil => simp [readPair]
    | cons j xs => cases xs <;> simp [readPair] at h ⊢ <;> omega

theorem pair_spec [Field K] [DecidableEq K] (x : Header N K) (h : x.Valid axis)
    (a : x.view.Suits g B k) (q : x.view.size ≤ 2) :
    readPair x.data.rows = some (u,v) ↔ Coordinates.order axis x.view.site.zone = [u,v] := by
  rw [h,readPair_spec _ (by rw [Coordinates.length_order,← a.size]; exact q)]

theorem pair_fee :
    askWork = inspectStack 2+test1+fields 3+(readNode 2+readNode 2)+2*arith1+produce 3+
      callWith 7+fields 2+produce 4+formNode 1+formNode 2+formNode 2+formNode 2+produce 2 := by
  simp only [askWork,two_mul]

variable [Field K] [DecidableEq K]

def enter (a : SiteRef N K) (b : ℕ) (e : TF.Engine (Fin N) K) (z : Physical N K) :=
  let p := writeSet a.rows
  let x : Header N K := ⟨a,p.value,e,b⟩
  let r := x.view.draw z
  Result.mk (x,r.value)
    (fields 3+callWith 1+p.cost+produce 3+produce 3+callWith 3+r.cost+produce 2)

theorem enter_exact (a : SiteRef N K) (h : a.Valid axis) (b : ℕ) (e : TF.Engine (Fin N) K)
    (z : Physical N K) :
    let x := enter a b e z
    x.value.1.Valid axis ∧ x.value.1.data.rows = a.rows ∧
      equip axis a.site b e z = ⟨(x.value.1.view,x.value.2),x.cost⟩ := by
  dsimp only [enter]
  refine ⟨?_,rfl,?_⟩
  · unfold SiteRef.Valid at h
    simp only [Header.Valid,Header.view,writeSet_value,h,Coordinates.order_set]
  · unfold equip
    rw [← h]
    rfl

end
end FastLDMI.Blocking.Tree.Front
