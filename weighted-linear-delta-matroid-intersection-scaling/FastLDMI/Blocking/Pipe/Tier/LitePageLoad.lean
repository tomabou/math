import FastLDMI.Blocking.Pipe.Tier.LitePages

/-! Packing a new column. The page loop reserves width-many cells even for partial blocks. Its source summary uses only the separately stored source list. -/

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

def loadPages (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) :=
  MM.tabulate (MM.Bound.given s.levels) fun j =>
    Result.mk (Page.load (entries o (s.tile j.val)) x).value (32*(s.width+1))

theorem load_budget (o : Arms.Dag.Order I) (s : Domain I) (n : ℕ) (x : I → K) :
    (Page.load (entries o (s.tile n)) x).cost ≤ 32*(s.width+1) :=
  (Page.load_ok ..).2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (s.small n)))

theorem loadPages_eq (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) :
    loadPages o s x = ⟨(fun j => Page.ofRow (s.tile j.val) x),MM.loopCost s.levels (32*(s.width+1))⟩ := by
  unfold loadPages
  simp only [(Page.load_ok ..).1]
  exact MM.tabulate_uniform .. 

def pack (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) : Result (Row I K) :=
  let p := loadPages o s x
  let b := light (entries o s.sources) x
  let q := fun n => if h : n < s.levels then p.value ⟨n,h⟩ else ⟨0,false⟩
  let fill := o.axis.len*(test1+2*fetch1+test1+store1+pass1)
  ⟨⟨erase s.ordinary x,b.value,q⟩,fill+callWith 3+p.cost+callWith 2+b.cost+produce 3⟩

theorem pack_eq (g : s.Valid) (o : Arms.Dag.Order I) (x : I → K) :
    (pack o s x).value = ofRow s x := by
  simp only [pack,loadPages_eq,(light_use ..).1,ofRow]
  congr 1
  funext n
  split
  · rfl
  next h =>
    have v : s.tile n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i e
      exact h ((Domain.tile_band e) ▸ Domain.inside g i)
    simp only [v,Page.ofRow]
    congr 1

theorem pack_cost (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) :
    (pack o s x).cost ≤
      60*(o.axis.len+1) + 50*s.levels*(s.width+1) := by
  have n : s.sources.card ≤ o.axis.len := by rw [Axis.length_eq];exact card_le_univ _
  have v := (light_use o s.sources x).2
  simp only [pack,loadPages_eq,MM.loopCost,callWith,fields,sendArgs,returnArgs,fetch1,
    test1,arith1,store1,pass1,produce]
  ring_nf at v ⊢
  omega

end Row

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

