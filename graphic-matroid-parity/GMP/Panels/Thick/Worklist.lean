import GMP.Panels.Thick.Proposals

/-!
# Charged creation of the child worklist

Read a bucket only when the first entry has been reached and the
grade test passes. The child decoder borrows the original atlas,
then returns its arrays before the next item is examined.
-/

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


def letter (v : Input × ℕ) := 2*Buckets.idAt (listing v.1) v.2 + 1

attribute [local irreducible] Navigation.junction Navigation.find

def stampAt {q : X → Input} {p : X → ℕ} (data : View Bit (fun x => (q x,p x))) :
    Code (fun z => steps (q z)) (fun z => label (q z) (p z)) := by
  let ht : Formula Bit (fun z : Input × ℕ => steps z.1) := by unfold steps; fixed_formula
  let aa : Formula Bit (fun z : Input × ℕ => z.1.2.2.1) := by fixed_formula
  let bb : Formula Bit letter := by unfold letter Buckets.idAt listing; fixed_formula
  let W := fun z => steps (q z)
  let height := Code.fixed W (Formula.focus data ht)
  let a := Code.fixed W (Formula.focus data aa)
  let b := Code.fixed W (Formula.focus data bb)
  let c : View Bit (fun z => chart (q z)) :=
    .comp data (q := fun z => chart z.1) (by unfold chart; certify_cost)
  let t : View Bit (fun z => (q z).1.1.2) :=
    .comp data (q := fun z => z.1.1.1.2) (by certify_cost)
  exact junctionCode c t height (.param _) a b

def arrange : Linear steps (fun z => (listing z).size) groups := by
  let capC : Code steps cap := .fixed _ (by unfold cap; fixed_formula)
  let lenC : Code steps (fun z => (listing z).size) :=
    .fixed _ (by unfold listing; fixed_formula)
  exact Buckets.makeCode (key := tag) capC lenC ((stampAt (q := Prod.fst) (p := Prod.snd) (.arg)).map (g := Prod.snd) (by fixed_formula))

def sidePair (z : (Trail.Source × ℕ) × ℕ × ℕ) := square z.1.1 z.2.1 z.2.2 z.1.2

def sideCode : Formula Bit sidePair := by
  unfold sidePair square issue noneHere
  fixed_formula [ageCode]

def combine (z : Pair × (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  decideAt z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2

def natural (A : Pair) (j d y hp hd lead p : ℕ) :=
  if d = 0 then line A
  else if lead = p then
    if hd < hp then
      if hd ≤ y then split j d y hd
      else drop
    else drop
  else drop

theorem natural_eq (A : Pair) (j d y hp hd lead p : ℕ) :
    natural A j d y hp hd lead p = decideAt A j d y hp hd lead p := by
  unfold natural decideAt
  split_ifs <;> first | rfl | omega

def combineCode : Formula Bit combine := by
  have h : combine = fun z =>
      natural z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 :=
    funext fun _ => (natural_eq _ _ _ _ _ _ _ _).symm
  let simple : Formula Bit (fun z : Pair × (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ =>
      natural z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) := by
    unfold natural line drop split noneHere
    fixed_formula
  exact h.symm ▸ simple

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


def scale (x : Table × ℕ) := steps x.1.1

attribute [local irreducible] Navigation.junction Navigation.find Navigation.loadOf Buckets.entry
def vote : Code scale advise := by
  let m := stampAt (q := fun z : Table × ℕ => z.1.1) (p := Prod.snd) (by certify_cost)
  let j := m.map (g := Prod.fst) (by fixed_formula)
  let d := m.map (g := Prod.snd) (by fixed_formula)
  let day := j.atField (s := fun z => z.1.1.2.1) (by certify_cost)
  let chart : View Bit (fun z : Table × ℕ => chart z.1.1) := by unfold chart; certify_cost
  let array : View Bit (fun z : Table × ℕ => z.1.1.2.2.2.2.2.1) := by certify_cost
  let ht : Code scale scale := .fixed _ (by unfold scale steps; fixed_formula)
  let limit : Code scale (fun z => cap z.1.1) := .fixed _ (by unfold cap; fixed_formula)
  let score₁ := loadCode ht (.param _) limit chart array j
  let score₂ := loadCode ht (.param _) limit chart array d
  let len : Code scale (fun z => (listing z.1.1).size) := .fixed _ (by unfold listing; fixed_formula)
  let lead := Buckets.itemCode len d (.number _ 0) (a := fun z => z.1.2) (by certify_cost)
  let position : Code scale Prod.snd := .fixed _ (by fixed_formula)
  let name : Code scale (fun z => letter (z.1.1,z.2)) :=
    .fixed _ (Formula.focus (h := fun z : Table × ℕ => (z.1.1,z.2)) (by certify_cost)
      (f := letter) (by unfold letter Buckets.idAt listing; fixed_formula))
  let paper := (name.both (day.both j)).after (Formula.focus
    (h := fun z : (Table × ℕ) × ℕ × ℕ × ℕ =>
      ((z.1.1.1.1.2.2.2.1.1,z.2.1),z.2.2.1,z.2.2.2))
    (by certify_cost) sideCode)
  exact (paper.both (m.both (day.both (score₁.both
    (score₂.both (lead.both position)))))).map combineCode

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


abbrev Desk := Table × Advice

def width (u : Desk) := steps u.1.1
def size (u : Desk) := Buckets.size u.1.2 (listing u.1.1).size u.2.2.1.1
def list (u : Desk) := Buckets.select (listing u.1.1) u.1.2 u.2.2.1.1

def fetch : Linear width size list :=
  Buckets.chooseCode (A := fun u : Desk => listing u.1.1) (by unfold listing; certify_cost)
    (a := fun u => u.1.2) (by certify_cost)
    (k := fun u => u.2.2.1.1) (.fixed _ (by fixed_formula))

abbrev Hold := ((ℕ × ℕ) × Array ℕ) × (Sparse × ℕ × Report) × Sparse × Advice

def replace (z : Desk × Array ℕ) : Hold × Call :=
  let r := z.1.1.1
  let a := z.1.2
  (((r.1.2.1.2,listing r),r.2,z.1.1.2,a),
    r.1.1,(r.1.2.1.1,a.2.1),r.1.2.2.1,r.1.2.2.2.1,z.2)

def restore (z : Hold × Call × Report) : Desk × Report :=
  let w := z.1
  let v := z.2.1
  (((((v.1,(v.2.1.1,w.1.1),v.2.2.1,v.2.2.2.1,w.1.2),w.2.1),w.2.2.1),w.2.2.2),z.2.2)

def launch (z : Desk × Array ℕ) : Run (Desk × Report) :=
  let w := frame work (replace z)
  (restore w.1,w.2)

theorem checkedLaunch : Checked Bit launch := by
  have f : Move Bit replace := by unfold replace listing; certify_cost
  have g : Move Bit restore := by unfold restore; certify_cost
  exact .output (.input f (.frame checkedWork)) g

theorem launch_back (u : Desk) (X : Array ℕ) (r : Report) :
    restore ((replace (u,X)).1,(replace (u,X)).2,r) = (u,r) := rfl

def finish (z : Desk × Report) := send z.1.2 z.1.1.1.1.2.1.1 z.2
def finishCode : Formula Bit finish := by unfold finish send noneHere; fixed_formula [Plugs.restrictCode]
def stopCode : Formula Bit (fun z : Desk => decide (z.2.2.1.1 = 0)) := by fixed_formula

def post (z : Desk × Report) : Run (Table × Pair) :=
  Cost.bind (finishCode.run z) fun y => ret (z.1.1,y)
def use (z : Desk) : Run (Table × Pair) :=
  Cost.bind (keep z (fetch.run z)) fun x => Cost.bind (launch x) post
def labor (z : Desk) : Run (Table × Pair) :=
  Cost.branch (stopCode.run z) (fun _ => ret (z.1,z.2.2.2)) (fun _ => use z)
def start (z : Table × ℕ) : Run (Table × Pair) :=
  Cost.bind (keep z (vote.run z)) fun v => labor (v.1.1,v.2)

theorem post_checked : Checked Bit post :=
  .bind finishCode.check (.value (p := fun z : (Desk × Report) × Pair => (z.1.1.1,z.2)) (by certify_cost))

theorem checkedUse : Checked Bit use :=
  fetch.checked.pipe (checkedLaunch.pipe post_checked)

theorem checkedLabor : Checked Bit labor :=
  .branch stopCode.check (.value (by certify_cost)) checkedUse

theorem checkedStart : Checked Bit start :=
  vote.checked.pipe (Checked.input (p := fun z : (Table × ℕ) × Advice => (z.1.1,z.2))
    (by certify_cost) checkedLabor)

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


def setup (z : Table × ℕ) : Desk := (z.1, advise z)
def ask (v : Desk) : Call := (replace (v,list v)).2

attribute [local irreducible] Navigation.work vote fetch launch finishCode stopCode

theorem idle (z : Table × ℕ) (skip : ¬ready (advise z)) :
    (start z).1 = (z.1,(advise z).2.2) ∧
    (start z).2 = (vote.run z).2 + (stopCode.run (setup z)).2 + 2 := by
  have eq := not_ne_iff.mp skip
  simp only [start,GMP.Reduction.ArrayCode.keep,Cost.bind,vote.value,labor,Cost.branch,stopCode.value,
    eq,decide_true,ite_true,ret,setup]
  exact ⟨trivial,by omega⟩

theorem launch_eq (v : Desk) (back : (work (ask v)).1.1 = ask v) :
    (launch (v,list v)).1 = (v,(work (ask v)).1.2) ∧
    (launch (v,list v)).2 = (work (ask v)).2 := by
  unfold launch
  change restore ((replace (v,list v)).1,(work (ask v)).1) = _ ∧ _ = _
  rw [← Prod.eta (work (ask v)).1,back]
  exact ⟨launch_back _ _ _,rfl⟩

theorem active (z : Table × ℕ) (go : ready (advise z))
    (back : (work (ask (setup z))).1.1 = ask (setup z)) :
    let v := setup z
    let result := work (ask v)
    (start z).1 = (z.1,finish (v,result.1.2)) ∧
    (start z).2 = (vote.run z).2 + (stopCode.run v).2 +
      (fetch.run v).2 + result.2 + (finishCode.run (v,result.1.2)).2 + 5 := by
  obtain ⟨val,fee⟩ := launch_eq _ back
  have eq : (advise z).2.1.1 ≠ 0 := go
  dsimp only
  unfold setup at *
  simp only [start,GMP.Reduction.ArrayCode.keep,Cost.bind,vote.value,labor,Cost.branch,stopCode.value,
    decide_eq_false eq,Bool.false_eq_true,ite_false,use,fetch.value,post,finishCode.value,
    val,fee,ret]
  exact ⟨trivial,by omega⟩

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {fee : ℕ → ℕ}

def Pay (fee cost : ℕ → ℕ) := ∀ (n d : ℕ) (z : Table × ℕ),
    scale z = Navigation.depth n →
    (ready (advise z) →
      let v := setup z
      let q := ask v
      size v = d ∧ (work q).1.1 = q ∧ (work q).2 ≤ fee n * (d+1)) →
    (start z).2 ≤ cost n * (d+1)

theorem priced (p : Poly Time.width fee) :
    ∃ cost, Poly Time.width cost ∧ Pay fee cost := by
  obtain ⟨a,b,t⟩ := vote.time
  obtain ⟨B,⟨c,e,r⟩,u⟩ := fetch.time
  obtain ⟨q,t₀⟩ := stopCode.bounded
  obtain ⟨s,t₁⟩ := finishCode.bounded
  have base := (depth_small id).plus 1
  let item := (((Poly.const Time.width a).mul (base.power b)).plus q)
  let extra := ((Poly.const Time.width c).mul (base.power e))
  refine ⟨_,(((item.add extra).add p).plus s).plus 5,?_⟩
  intro n d z depth eq
  have time := t z
  rw [depth] at time
  change (vote.run z).2 ≤ _ at time
  have stop := t₀ (setup z)
  change (start z).2 ≤
    (a*(Navigation.depth n+1)^b+q+c*(Navigation.depth n+1)^e+fee n+s+5)*(d+1)
  let x := a*(Navigation.depth n+1)^b+q
  let y := c*(Navigation.depth n+1)^e
  have xle : x ≤ x*(d+1) := by rw [Nat.mul_succ]; omega
  have sle : s+5 ≤ (s+5)*(d+1) := by rw [Nat.mul_succ]; omega
  by_cases go : ready (advise z)
  · obtain ⟨count,back,bound⟩ := eq go
    have debit := (u (setup z)).trans (Nat.mul_le_mul_right _ (r (setup z)))
    change _ ≤ c*(scale z+1)^e * (size (setup z)+1) at debit
    rw [depth,count] at debit
    change _ ≤ y*(d+1) at debit
    have done := t₁ (setup z,(work (ask (setup z))).1.2)
    rw [(active z go back).2]
    change _ ≤ (x+y+fee n+(s+5))*(d+1)
    simp only [Nat.add_mul] at sle ⊢
    omega
  rw [(idle z go).2]
  have le : x + y + fee n + s + 5 ≤ (x + y + fee n + s + 5)*(d+1) := by
    rw [Nat.mul_succ]; omega
  exact le_trans (by dsimp [x,y]; omega) le

end GMP.Panels.Thick.Offering
