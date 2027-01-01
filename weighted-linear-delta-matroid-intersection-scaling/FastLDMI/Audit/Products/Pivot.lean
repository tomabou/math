import FastLDMI.Audit.Peak.Specialize
import FastLDMI.PageAudit.Scale
import FastLDMI.Blocking.Pipe.Tier.LiteResidue

/-!
# Reusing the tested denominator in the packed residual

The input and output are immutable page handles. Conversion to a function
on the ambient axis occurs only in the specification. No directory, page or
support report is reconstructed. Row.blend retains its own charged program.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PivotCost
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
open MM (Result)
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
  [Fintype I] [Fintype X] {w : Zone I X K} {q : Room w.plan.slot}
  (s : Stage w q) (x y : Row I K) (k : I)

/-- Inline the already specialized packed-row access. The lane and
offset are the indices of the installed page list. -/
def pull (a : Domain I) (r : Row I K) (k : I) : Evaluation K :=
  if k ∈ a.ordinary then
    ⟨(r.pages (bandOf a.width k)).data k,[.fetch,.branch,.fetch,.fetch,.fetch,.fetch]⟩
  else ⟨r.base k,[.fetch,.branch,.load,.fetch]⟩

omit [Field K] [DecidableEq K] in
theorem pull_ok (a : Domain I) (r : Row I K) (k : I) :
    (pull a r k).value = Row.read a r k ∧ (pull a r k).events.length ≤ 6 := by
  simp only [pull,Row.read]
  split <;> simp

def compute : Result (Row I K) :=
  let v := pull s.area y k
  if v.value = 0 then
    ⟨y,v.events.length + [Event.zero,.branch].length + produce 1⟩
  else
    let u := pull s.area x k
    let z := u.value / v.value
    let r := Row.blend w.plan.row s.area y x z
    ⟨r.value,v.events.length + [Event.zero,.branch].length + u.events.length +
      [Event.divide].length + callWith 5 + r.cost + produce 1⟩

theorem compute_ok {f g : I → K} (a : x = Row.ofRow s.area f) (b : y = Row.ofRow s.area g) :
    let r := compute s x y k
    let t := s.residual f g k
    r.value = Row.ofRow s.area t.value ∧ Row.read s.area r.value = t.value ∧ r.cost ≤ t.cost := by
  obtain ⟨i,j⟩ := pull_ok s.area x k
  obtain ⟨m,n⟩ := pull_ok s.area y k
  rw [show Row.read s.area x = f by rw [a,Row.read_ok s.valid]] at i
  rw [show Row.read s.area y = g by rw [b,Row.read_ok s.valid]] at m
  have v : directRow = 8 := rfl
  have h : test1 = 1 := rfl
  have t : arith1 = 1 := rfl
  simp only [compute,Stage.residual,i,m,List.length_cons,List.length_nil,v,h,t]
  split <;> simp only
  · exact ⟨b,by rw [b,Row.read_ok s.valid],by omega⟩
  refine ⟨?_,?_,?_⟩
  · simp only [a,b,s.scale_kept]
  · rw [a,b];rfl
  simp only [Stage.applyScale]
  subst x y
  omega


/-! Installation on a numeric axis, permitting stale contents everywhere
outside a page's own addresses. Both the guarded denominator test and
the charged row operation now use actual handles and the paid inventory. -/
section
open PeakAudit FastLDMI.PageAudit
variable {n : ℕ} {z : Zone (Fin n) X K} {rq : Room z.plan.slot}
  (b : Stage z rq) (l : List (Inventory n)) (tmp : Fin n → K)
  (old : FastLDMI.PageAudit.Space n K) (p r : Row (Fin n) K) (i : Fin n)

def installed : Evaluation (Row (Fin n) K) :=
  let v := pull b.area r i
  if v.value = 0 then
    ⟨r,v.events ++ [.zero,.branch,.load,.store,.jump]⟩
  else
    let u := pull b.area p i
    let w := FastLDMI.PageAudit.scale b l tmp old r p (u.value / v.value)
    ⟨w.value,v.events ++ [.zero,.branch] ++ u.events ++
      [.divide,.load,.load,.load,.load,.store,.store,.store,.store,.jump] ++
      w.events ++ [.load,.store,.jump]⟩

theorem installed_ok (o : z.plan.row = numericOrder n)
    (h : FastLDMI.PageAudit.Ordered b.area b.area.levels l)
    {f g : Fin n → K} (a : FastLDMI.PageAudit.Same b.area p (Row.ofRow b.area f))
    (y : FastLDMI.PageAudit.Same b.area r (Row.ofRow b.area g)) :
    let u := installed b l tmp old p r i
    let t := b.residual f g i
    FastLDMI.PageAudit.Same b.area u.value (Row.ofRow b.area t.value) ∧ Row.read b.area u.value = t.value ∧
      u.events.length ≤ t.cost := by
  obtain ⟨j,c⟩ := pull_ok b.area p i
  obtain ⟨k,d⟩ := pull_ok b.area r i
  have e := (same_read b.valid a).trans (Row.read_ok b.valid _)
  have t := (same_read b.valid y).trans (Row.read_ok b.valid _)
  rw [e] at j
  rw [t] at k
  simp only [installed,Stage.residual,j,k]
  split <;> simp only [List.length_append,List.length_cons,List.length_nil]
  · refine ⟨y,t,?_⟩
    change _ ≤ 8+1+3
    omega
  obtain ⟨x,u,w⟩ := FastLDMI.PageAudit.scale_ok b l tmp old r p (f i / g i) o h y a
  refine ⟨x,u,?_⟩
  change _ ≤ 2*8+1+1+9+_+3
  omega

end

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PivotCost
