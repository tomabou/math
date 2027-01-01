import FastLDMI.Blocking.Pipe.Tier.LiteBump

/-! The live name table overlays point writes and class replacements on a frozen base. Stacks of affected addresses permit constant-time reads and cheap relabeling. -/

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

structure Directory (X : Type) where
  base : X → X
  index : X → List X
  listed : Finset X
  points : List X
  written : Finset X
  values : X → X
  classes : List X
  remap : X → X

namespace Directory
variable {r : Directory X}

def key (r : Directory X) (a : X) :=
  if a ∈ r.written then r.values a else r.remap (r.base a)

def age (r : Directory X) := r.points.length+r.classes.length

structure Sound (r : Directory X) : Prop where
  matchSet : r.written = r.points.toFinset
  clear : ∀ i ∉ r.classes, r.remap i = i
  descending : ∀ i, (r.index i).Pairwise (· > ·)
  member : ∀ a ∉ r.written, ∀ i, a ∈ r.index i ↔ a ∈ r.listed ∧ r.base a = i

def start (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) : Result (Directory X) :=
  let b := build d σ Z
  ⟨⟨σ,b.value,Z,[],∅,id,[],id⟩,
    callWith 3 + b.cost + 3*(callWith 2+d.axis.len*(test1+store1+pass1)) + produce 8⟩

@[simp] theorem key_start (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) :
    (start d σ Z).value.key = σ := by funext a;simp [start,key]

theorem sound_start [Fintype X] (h : Sorted d) (σ : X → X) (Z : Finset X) :
    (start d σ Z).value.Sound :=
  ⟨by simp [start],fun _ _ => rfl,build_order h σ Z,fun _ _ _ => mem_build⟩

def admit (r : Directory X) (a : X) (publicName : Bool) : Result (Directory X) :=
  ⟨{r with
      listed := if publicName then insert a r.listed else r.listed
      points := a::r.points
      written := insert a r.written
      values := Function.update r.values a a},
    fields 8 + test1+3*store1+produce 2+produce 8⟩

@[simp] theorem key_admit (r : Directory X) (a : X) (z : Bool) :
    (r.admit a z).value.key = Function.update r.key a a := by
  funext b
  by_cases m : b = a
  · subst b;simp [admit,key]
  simp [admit,key,m]

theorem Sound.admit (h : r.Sound) (a : X) (z : Bool) :
    (r.admit a z).value.Sound := by
  refine ⟨by simp [Directory.admit,h.matchSet],h.clear,h.descending,?_⟩
  intro b n i
  simp only [Directory.admit,mem_insert,not_or] at n
  cases z <;> simp [Directory.admit,h.member b n.2,n.1]

def merge (r : Directory X) (a b : X) : Result (Directory X) :=
  let x := r.key a
  let y := r.key b
  let ls := y::r.classes
  ⟨{r with classes := ls
           remap := spread x y ls r.remap
           values := spread x y r.points r.values},
    fields 8 + 2*(3*fetch1+test1+callWith 2)+produce 2+
      2*callWith 4+replaceCost ls.length+replaceCost r.points.length+produce 8⟩

theorem Sound.key_merge (h : r.Sound) (a b : X) :
    (r.merge a b).value.key = fuse r.key a b := by
  funext i
  have v := spread_complete (r.key a) (r.key b) r.classes r.remap h.clear
  by_cases p : i ∈ r.written
  · have q := h.matchSet ▸ p
    simpa [merge,key,p,spread_at,List.mem_toFinset.mp q,swapTo,fuse]
  simp only [merge,key,p,if_false,fuse]
  exact v _

theorem Sound.merge (h : r.Sound) (a b : X) : (r.merge a b).value.Sound := by
  refine ⟨h.matchSet,?_,h.descending,h.member⟩
  intro i p
  change i ∉ r.key b::r.classes at p
  exact (spread_at ..).trans ((if_neg p).trans (h.clear _ (fun q => p (.tail _ q))))

end Directory

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

