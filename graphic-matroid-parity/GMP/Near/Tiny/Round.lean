import GMP.Near.Tiny.Incoming

/-!
# Constant-cost inspection and a single local state transition
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {E : Type}

def request (v : Round E) := message v.1.2.2 v.2.1 v.2.2

def lookup (v : Round E) := fetch (v.1.1.2.1,request v)

def inspect (a : Bins.Access E) (v : Incoming E) (s x : ℕ) (r : Reply) : Pair × Bool :=
  let i := (Short.name v.2.2.1.1.2 (owner v) (r.1-1)).1
  if r.1 = 0 then ((s,0),true)
  else if Bins.alive a (payload v,i) then
    if permits a (payload v,i,ref v) then ((s,i+1),true)
    else ((r.2.2.1,r.2.2.2),false)
  else ((r.2.1,x),false)

def act (a : Bins.Access E) (v : Round E) :=
  inspect a v.1.1 v.2.1 v.2.2 (lookup v)

def lookupFormula (E : Type) : Formula Bit (lookup (E := E)) := by
  unfold lookup request message
  exact Formula.focus (by certify_cost) fetchFormula

abbrev RowInput (E : Type) := (Round E × Reply) × ℕ

def classify (a : Bins.Access E) (z : RowInput E) : Pair × Bool :=
  let v := z.1.1.1.1
  let s := z.1.1.2.1
  let x := z.1.1.2.2
  let r := z.1.2
  let i := z.2
  if r.1 = 0 then ((s,0),true)
  else if Bins.alive a (payload v,i) then
    if permits a (payload v,i,ref v) then ((s,i+1),true)
    else ((r.2.2.1,r.2.2.2),false)
  else ((r.2.1,x),false)

def classifyFormula (a : Bins.Access E) : Formula Bit (classify a) := by
  unfold classify payload ref choice
  fixed_formula [Bins.aliveFormula a,permitFormula a]

def inspectFormula (a : Bins.Access E) :
    Formula Bit (fun z : Round E × Reply => inspect a z.1.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let i : Formula Bit (fun z : Round E × Reply =>
      (Short.name z.1.1.1.2.2.1.1.2 (owner z.1.1.1) (z.2.1-1)).1) := by fixed_formula
  exact i.save (classifyFormula a)

def actFormula (a : Bins.Access E) : Formula Bit (act a) :=
  (lookupFormula E).save (inspectFormula a)

def loop (a : Bins.Access E) := retry (fun z => z.2.1) (actFormula a)

theorem checkedLoop (a : Bins.Access E) :
    Checked Bit (fun z => keep z.1 (loop a z)) :=
  checkedRetry (.fst (.snd .arg)) (actFormula a)

end GMP.Near.Tiny
