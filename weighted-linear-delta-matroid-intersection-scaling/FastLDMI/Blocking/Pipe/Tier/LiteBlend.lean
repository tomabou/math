import FastLDMI.Blocking.Pipe.Tier.LitePageEdit

/-! A zero multiplier returns the second handle. Only a genuine arithmetic combination traverses the full row and rebuilds its support summaries. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

namespace Row
variable {s : Domain I}

def blend (o : Arms.Dag.Order I) (s : Domain I) (p q : Row I K) (z : K) :
    Result (Row I K) :=
  if z = 0 then ⟨q,test1+produce 1⟩
  else
    let x := read s q - z • read s p
    let r := pack o s x
    let locate := 3*fetch1+test1+2*fetch1
    let scan := o.axis.len*(test1+2*locate+2*arith1+store1+pass1)
    ⟨r.value,test1+scan+callWith 3+r.cost+produce 1⟩

theorem blend_ok (g : s.Valid) (o : Arms.Dag.Order I) (x y : I → K) (z : K) :
    (blend o s (ofRow s x) (ofRow s y) z).value = ofRow s (y-z • x) := by
  rw [blend]
  split
  next h => simp [h]
  simp only [read_ok g,pack_eq g]

def fullCost (o : Arms.Dag.Order I) (s : Domain I) :=
  100*(o.axis.len+1) + 50*s.levels*(s.width+1)

theorem blend_cost (o : Arms.Dag.Order I) (s : Domain I) (p q : Row I K) (z : K) :
    (blend o s p q z).cost ≤ 8 + (if z = 0 then 0 else fullCost o s) := by
  rw [blend]
  split
  · simp only [];scalar_charges
  have t := pack_cost o s (read s q-z • read s p)
  simp only [fullCost]
  scalar_charges

def spent (o : Arms.Dag.Order I) (s : Domain I) (z : K) :=
  (if z = 0 then 0 else fullCost o s)

theorem blend_paid (o : Arms.Dag.Order I) (s : Domain I) (p q : Row I K) (u v : K) :
    (blend o s p q (v/u)).cost ≤ 8 + spent o s v := by
  refine (blend_cost ..).trans (Nat.add_le_add_left ?_ _)
  by_cases e : v / u = 0
  · simp [e]
  have h : v ≠ 0 := fun t => e (by rw [t,zero_div])
  simp [e,h,spent]

end Row

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

