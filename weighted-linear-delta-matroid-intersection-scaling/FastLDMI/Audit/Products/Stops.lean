import FastLDMI.Audit.Sites.StampedCheck

/-!
# The final tests of the normalization loops

The closed forms charge their fixed terms separately from the iterations.
Here the guards are attached directly to the empty cases. A complemented
membership test seeds the column accumulator. The column's five fixed
actions are the four elementary probe actions and the final loop guard.
-/
namespace FastLDMI.Audit.Sites.Stop
open LDMI Matrix Arms Arms.Dag Arms.Coordinates
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {X : Card V K} {d : Axis V} {s : Finset V} {l : List V}
  (B : Matrix V V K) (D : Finset V)

def outside (X : Card V K) (j : V) : Measured Bool :=
  let t := X.keys.table.stamp j
  if t < X.keys.len then
    ⟨decide (X.keys.table.back t ≠ some j),steps [.read,.jump,.read,.jump]⟩
  else ⟨true,steps [.read,.jump,.read,.write]⟩

omit [Field K] [DecidableEq K] in
theorem outside_ok (X : Card V K) (j : V) :
    outside X j = ⟨!(quick X.keys j).result,4⟩ := by
  simp only [outside,quick]
  split <;> simp [steps]

/-- The normal is read only on the list of stored coordinates. The
branch at the empty list returns the bit already in the accumulator. -/
def inner (X : Card V K) (j : V) : List V → Bool → Measured Bool
  | [],b => ⟨b,steps [.jump]⟩
  | i::r,b =>
    let p := decide (X.normal i = 0)
    let q := decide (B i j ≠ 0)
    let t := inner X j r (b && (p || q))
    ⟨t.result,steps [
      .jump,.read,.read,.read,.jump,.read,.read,.jump,.jump,.jump,.write,.jump]+t.time⟩

theorem inner_ok (X : Card V K) (j : V) (r : List V) (b : Bool) :
    let t := Audit.Scan.inner B X.label.site j r
    inner B X j r b = ⟨b && t.result,1+t.time⟩ := by
  induction r generalizing b with
  | nil => cases b <;> rfl
  | cons i r ih =>
    simp only [inner,ih,Audit.Scan.inner,Card.label,Label.site,Bool.and_assoc,
      steps,List.length_cons,List.length_nil]
    congr 1
    omega

def hitColumn (X : Card V K) (j : V) : Measured Bool :=
  let v := outside X j
  let t := inner B X j X.keys.rows v.result
  ⟨t.result,v.time+t.time⟩

theorem hitColumn_ok (h : Indexed X.keys) (j : V) :
    hitColumn B X j = probe B X j := by
  simp only [hitColumn,inner_ok,outside_ok,probe,h.quick_at,steps,List.length_cons,
    List.length_nil,Nat.add_assoc,Nat.zero_add]

def loop (X : Card V K) : List V → Bool → Measured Bool
  | [],b => ⟨b,steps [.jump]⟩
  | j::r,b =>
    let v := hitColumn B X j
    let t := loop X r (b || v.result)
    ⟨t.result,steps [.jump,.read,.read,.jump,.write]+v.time+t.time⟩

theorem loop_ok (h : Indexed X.keys) (l : List V) (b : Bool) :
    let t := sweep B X l
    loop B X l b = ⟨b || t.result,1+t.time⟩ := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons j l ih =>
    simp only [loop,ih,hitColumn_ok B h,sweep,Bool.or_assoc,steps,List.length_cons,
      List.length_nil]
    congr 1
    omega

def check (X : Card V K) (l : List V) : Measured Bool :=
  let t := loop B X l false
  ⟨t.result,steps [.read,.write]+t.time+steps [.write]⟩

theorem check_ok (h : Indexed X.keys) (r : Ready d X.keys.rows) (c : l = order d s) :
    check B X l = TJ.Seed.check d B s X.label.site := by
  rw [← Audit.Scan.check_exact,check,loop_ok B h,sweep_exact h,Audit.Scan.check]
  rw [show order d X.label.site.zone = X.keys.rows from r.symm,c]
  simp only [Bool.false_or,steps,List.length_cons,List.length_nil]
  congr 1
  omega

/-- Transfer three fixed actions to the terminal test and the
fallback read and return. The candidate is an index and a zone handle. -/
def first (p : V) : List V → Measured V
  | [] => ⟨p,steps [.jump,.read,.write]⟩
  | i::r =>
    let t := first p r
    ⟨if i ∉ D then i else t.result,steps [
      .read,.jump,.read,.read,.jump,.read,.jump,.read,.jump,.write,.write]+t.time⟩

theorem first_ok (p : V) (r : List V) :
    let t := Audit.Scan.first D p r
    first D p r = ⟨t.result,3+t.time⟩ := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [first,ih,Audit.Scan.first,steps,List.length_cons,List.length_nil]
    congr 1
    omega

def replace (X : Card V K) : Measured (Label V K) :=
  let t := first D X.pivot X.keys.rows
  ⟨⟨X.keys.rows,t.result,Star.unitVec K t.result⟩,
    t.time+steps [.read,.read,.read,.write,.write,.write,.write]⟩

omit [DecidableEq K] in
theorem replace_ok (r : Ready d X.keys.rows) :
    let w := replace D X
    let t := TJ.Seed.substitute d D X.label.site
    w.result.site = t.result ∧ w.time = t.time := by
  rw [← Audit.Scan.substitute_exact]
  simp only [replace,first_ok,Audit.Scan.substitute,
    show order d X.label.site.zone = X.keys.rows from r.symm,
    steps,List.length_cons,List.length_nil]
  rw [show X.label.site.pivot = X.pivot from rfl]
  exact ⟨rfl,by omega⟩

end
end FastLDMI.Audit.Sites.Stop
