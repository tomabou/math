import GMP.Near.Typed.Routes

/-!
# Enumerating logical neighbors

Each port offers 32 input signatures. The reverse orientation tests
the same transfer with the arguments exchanged, keeping the bit.
-/

namespace GMP.Near.Typed

open GMP.Cost GMP.Near.Fixed GMP.Near.Route

abbrev Mode := Bool × Frame
abbrev Base := Mode × Vertex
abbrev Slot := Mode × Vertex × ℕ

def pick (p : Quad × ℕ) : Code :=
  if p.2 = 0 then p.1.1 else
  if p.2 = 1 then p.1.2.1 else
  if p.2 = 2 then p.1.2.2.1 else p.1.2.2.2

def ports (y : Base) :=
  if y.1.1 then inputList (y.1.2,y.2.1) else outputList (y.1.2,y.2.1)

def candidate (y : Slot) : Vertex :=
  let qs := ports (y.1,y.2.1)
  (pick (qs,y.2.2/32),y.2.2%32,y.2.1.2.2)

def compatible (y : Frame × Vertex × Vertex) :=
  let x := y.1
  let u := y.2.1
  let v := y.2.2
  if test (x,u.1,v.1) then
    decide (u.2.1 < 32) && decide (v.2.1 < 32) &&
      decide (castType (x,u.1,v.1,u.2.1) = v.2.1)
  else false

def transit (y : Slot) :=
  let v := candidate y
  let ok := if y.1.1 then compatible (y.1.2,v,y.2.1) else compatible (y.1.2,y.2.1,v)
  (v,ok)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

def pickFormula : Formula F pick := by fixed_formula
def portFormula : Formula F ports := by fixed_formula [inputFormula (F := F),outputFormula (F := F)]
def candidateFormula : Formula F candidate := by
  fixed_formula [pickFormula (F := F),portFormula (F := F)]

def compatibleFormula : Formula F compatible := by
  fixed_formula [testFormula (F := F),castFormula (F := F)]

def transitFormula : Formula F transit := by
  fixed_formula [candidateFormula (F := F),compatibleFormula (F := F)]

end Syntax

variable {x : Frame} {u v : Vertex} {R K i j : ℕ} {f : Bool} {p : Code} {q : Quad}

theorem listed_of_pick (q : Quad) (j : ℕ) : listed q (pick (q,j)) := by
  simp only [pick,listed]
  split_ifs <;> tauto

theorem pick_of_listed (h : listed q p) : ∃ j < 4, pick (q,j) = p := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  exact ⟨3,by decide,rfl⟩

theorem compat_iff (same : u.2.2 = v.2.2) :
    compatible (x,u,v) = true ↔ Carries x u v := by
  simp only [compatible]
  split
  next yes =>
    have valid := test_iff.mp yes
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun p => ⟨valid,p.1.1,p.1.2,same,p.2⟩,fun h => ⟨⟨h.small,h.large⟩,h.sig⟩⟩
  next no =>
    exact ⟨fun h => Bool.noConfusion h,fun h => (no (test_iff.mpr h.edge)).elim⟩

theorem available (edge : dispatch x f u v) : listed (ports ((f,x),u)) v.1 := by
  cases f
  · have p : Carries x u v := edge
    simp only [ports,Bool.false_eq_true,ite_false,p.edge.source.output]
    exact p.edge.reaches
  have p : Carries x v u := edge
  simp only [ports,ite_true,p.edge.target.input]
  exact p.edge.receives

theorem transit_iff :
    (transit ((f,x),u,j)).2 = true ↔ dispatch x f u (candidate ((f,x),u,j)) := by
  cases f
  · exact compat_iff rfl
  exact compat_iff rfl

theorem has_channel (edge : dispatch x f u v) :
    ∃ j < 128, transit ((f,x),u,j) = (v,true) := by
  obtain ⟨i,lt,eq⟩ := pick_of_listed (available edge)
  have sig := edge.dst.2
  have bit : v.2.2 = u.2.2 := by cases f; exact edge.bit.symm; exact edge.bit
  let j := 32*i+v.2.1
  have slot : j/32 = i ∧ j%32 = v.2.1 := by unfold j; omega
  have map : candidate ((f,x),u,j) = v := by
    simp only [candidate,slot.1,slot.2,eq,← bit]
  have ok := (transit_iff (f := f) (x := x) (u := u) (j := j)).mpr (map.symm ▸ edge)
  exact ⟨j,by unfold j; omega,Prod.ext map ok⟩

def grade (x : Frame) (f : Bool) (u : Vertex) :=
  let bound := 3*x.H+38
  if f then min bound (weight x u.1) else bound - weight x u.1

theorem grade_le (x : Frame) (f : Bool) (u : Vertex) : grade x f u ≤ 3*x.H+38 := by
  cases f
  · exact Nat.sub_le ..
  exact min_le_left ..

theorem dispatch.decrease (edge : dispatch x f u v) (h : Route.Ready x R K) :
    grade x f v < grade x f u := by
  cases f
  · have c : Carries x u v := edge
    have le := c.edge.target.bound h
    have lt := (c.edge.grows h).order
    simp only [grade,Bool.false_eq_true,ite_false]
    omega
  have c : Carries x v u := edge
  have lt := (c.edge.grows h).order
  simp only [grade,ite_true,min_eq_right (c.edge.target.bound h),min_eq_right (c.edge.source.bound h)]
  exact lt

end GMP.Near.Typed
