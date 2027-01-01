import FastLDMI.Execution.Spine

/-! # Forecast in head-first stack order

The two reported coordinates are the elements of the stored site list.
The frame on a trial is the tail pointer. None of the four execution
rules scans it, copies it or looks for its final element. -/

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

variable [Field K] [DecidableEq K]

inductive Walk (axis : Axis (Fin N)) (g : Fin N → Fin N) (B : Sq K N)
    (k quota : ℕ) : ℕ → Stack N K → Forecast N K → ℕ → Prop
  | nil {acc b z} :
      Walk axis g B k quota acc ⟨[],b,z⟩ (.empty ⟨[],b,z⟩) (readNode 0+produce 2)
  | halt {acc ll X b z} : ¬proceed quota acc X.size →
      Walk axis g B k quota acc ⟨X::ll,b,z⟩ (.empty ⟨X::ll,b,z⟩) (endWork 2)
  | grow {acc ll X b z rr c w t f m} :
      proceed quota acc X.size → 2 < X.size →
      Expand axis g B k X.site.zone b z rr c w t →
      Walk axis g B k quota (acc+X.size) ⟨(push ll rr).value,c,w⟩ f m →
      Walk axis g B k quota acc ⟨X::ll,b,z⟩ (f.prepend X b) (Front.grow ll rr t + m)
  | leaf {acc ll X b z u v f m} :
      proceed quota acc X.size → X.size ≤ 2 → Coordinates.order axis X.site.zone = [u,v] →
      Walk axis g B k quota (acc+2) ⟨ll,b+2,z⟩ f m →
      Walk axis g B k quota acc ⟨X::ll,b,z⟩ (f.post X ⟨ll,u,v,b⟩) (askWork+m)

theorem walk_from (p : Project axis g B k quota acc s f t) :
    Walk axis g B k quota acc (stack s) (forecast f) t := by
  induction p with
  | nil => exact .nil
  | halt a =>
    rw [empty,newest]
    exact .halt a
  | @grow acc ll X b z rr c w t f m a h e _ ih =>
    rw [newest,prepend,← grow_eq]
    refine .grow a h e ?_
    rw [push_eq]
    exact ih
  | leaf a h e _ ih =>
    rw [newest,post]
    exact .leaf a h e ih

theorem walk_to (w : Walk axis g B k quota acc s f t) :
    Project axis g B k quota acc (stack s) (forecast f) t := by
  induction w with
  | nil => exact .nil
  | halt a =>
    rw [empty,expose]
    exact .halt a
  | @grow acc ll X b z rr c w t f m a h e _ ih =>
    have p : grow ll rr t = growWork ll.reverse rr t := by
      simpa only [List.reverse_reverse] using grow_eq ll.reverse rr t
    rw [expose,prepend,p]
    refine .grow a h e ?_
    rw [push_new] at ih
    simp only [stack,List.reverse_reverse] at ih
    exact ih
  | leaf a h e _ ih =>
    rw [expose,post]
    exact .leaf a h e ih

theorem walk_exact :
    Project axis g B k quota acc s f t ↔ Walk axis g B k quota acc (stack s) (forecast f) t :=
  ⟨walk_from, fun w => by simpa only [stack_stack,forecast_forecast] using walk_to w⟩

end
end FastLDMI.Blocking.Tree.Front
