import GMP.Time.Search.Modes
import GMP.Time.Search.Heads

/-!
# The scalar decision between reuse and insertion

The choice is obtained by comparing the two recovered exit names.
The orientation bit for a new tip comes from the level of the common
anchor, read from its active slot.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Climb.Blend

def upper (w : Call × Found × Stamps) : Run Plan :=
  let z := w.1
  let a := w.2.1
  branch (Cost.eq a.left a.right)
    (fun _ =>
      Cost.bind (Cost.read w.2.2 a.left (0,0)) fun clock =>
      Cost.bind (reserve (z.base,z.used,clock.1)) fun pair =>
      Cost.bind (entrance (a.highSize,0,a.work.high.stack)) fun g =>
      Cost.bind (entrance (a.lowSize,g,a.work.low.stack)) fun b =>
      ret ((z.round,0,a.joint),(false,z.x,z.y,pair.2,a.left),
        (pair.1,pair.2,g,b,a.left,true)))
    (fun _ => ret ((z.round,0,a.joint),(false,z.x,z.y,0,0),none))

theorem upper_checked : Expr Bit upper := by
  unfold upper none
  certify_cost [reserve_checked,entrance_checked]

theorem upper_cost (z : Call) (a : Found) (p : Stamps) : (upper (z,a,p)).2 ≤ 29 := by
  by_cases e : a.left = a.right
  · simp only [upper,Cost.eq,decide_eq_true e,branch,ite_true,Cost.read,Cost.bind,
      reserve_cost,ret]
    have := entrance_cost a.highSize 0 a.work.high.stack
    have := entrance_cost a.lowSize (entrance (a.highSize,0,a.work.high.stack)).1 a.work.low.stack
    omega
  simp [upper,Cost.eq,branch,e,ret]

variable {n m k : ℕ} {x y g : Node n m} {t : UMP.HI.State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {f : Fork (Node n m)}
  {p : Stamps} {q : Guide} {r : Found}

def reusePlan (t : UMP.HI.State (Node n m) Bit) (k : ℕ) (x y : Node n m)
    (f : Fork (Node n m)) : Plan :=
  ((k,0,common t f),Routes.joinPlan x y 0 0,none)

def insertPlan (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (t : UMP.HI.State (Node n m) Bit)
    (k : ℕ) (x y : Node n m) (f : Fork (Node n m)) (g : Node n m) : Plan :=
  let d := (config A s).step t f g
  ((k,0,common t f),Routes.joinPlan x y (num d.tip) (num f.left),
    Probe.plan d (f.low.head?.getD g))

theorem reused (data : r.Matches q t f) (diff : f.left ≠ f.right)
    (p : Stamps) (k : ℕ) (x y : Node n m) :
    (upper (call t k x y,r,p)).1 = reusePlan t k x y f := by
  simp [upper,call,Cost.eq,data.high,data.low,Names.injective.eq_iff,diff,branch,ret,
    data.center,reusePlan,Routes.joinPlan,Call.round,Call.x,Call.y]

theorem ordinary_inside (m : (config A s).NewArm t f g) :
    ((config A s).step t f g).inside (f.low.head?.getD g) = true := by
  apply m.inside
  apply f.contains
  cases low : f.low.head? with
  | none => exact List.mem_append_left _ (List.mem_of_mem_head? m.first)
  | some z => exact List.mem_append_right _ (List.mem_of_mem_head? low)

theorem inserted (bank : (config A s).Bank) (scan : (config A s).MergeScan t k x y)
    (found : t.fork x y = some f) (m : (config A s).NewArm t f g) (visible : Visible t)
    (loc : Located p t.vl) (data : r.Matches q t f) :
    (upper (call t k x y,r,p)).1 = insertPlan A s t k x y f g := by
  let c := config A s
  have ready := scan.step.ready.good
  have route := (scan.found bank found).1
  have e := entrances bank scan found
  obtain ⟨pendingG,par⟩ := Roll.Upper.anchor bank scan m
  have listed : t.Listed f.left := par ▸ visible g pendingG
  have h := Roll.Upper.at_level ready loc listed
  have side := route.color f.left m.splice.anchor
  have pair := reserve_val ready f.left _ side g (f.inside t)
  have exits : r.left = r.right := data.high.trans ((congrArg num m.same).trans data.low.symm)
  simp only [upper,Cost.eq,decide_eq_true exits,branch,ite_true]
  simp only [Cost.bind,Cost.read,ret,
    call,Call.base,Call.used,Call.round,Call.x,Call.y,data.high,data.center,
    data.first e m.first,data.second e,insertPlan,Routes.joinPlan,Probe.plan,ordinary_inside m]
  unfold stamp at h
  rw [h,pair]
  rfl

end GMP.Search.Change
