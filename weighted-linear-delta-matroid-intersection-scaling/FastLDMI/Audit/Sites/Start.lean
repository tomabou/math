import FastLDMI.Audit.Sites.Prefix

/-!
Replace the aggregate startup charge of the many-source compiler.
The two counted address loops, one complete assignment pass and the
tag-list traversal account for the exact setup. The initial storage
may be arbitrary. No precomputed order table is required.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
noncomputable section
variable {A I : Type} [LinearOrder A] [LinearOrder I]

structure Plan (A I K : Type) where
  store : Idx A I → Stamp A I K
  pairs : List (Idx A I × Idx A I)

def Plan.classes (s : Plan A I K) := fun i => (s.store i).representative
def Plan.names (s : Plan A I K) := fun i => (s.store i).symbol
def Plan.keys (s : Plan A I K) := fun i => (s.store i).key

variable [Fintype A] [Fintype I]
def Plan.active (s : Plan A I K) := univ.filter (fun i => (s.store i).mask)
def Plan.initial (s : Plan A I K) := univ.filter (fun i => (s.store i).whole)

variable [Fintype V]
abbrev Addr (l : List V) (n : ℕ) := Idx (TJ.Queue.Start l) (Fin n)

def launch (l : List V) (n : ℕ) (C : Board (Addr l n) K)
    (p : TJ.Queue.Start l) (a : Finset (Fin n)) (T : List (Fin n × Fin n))
    (old : Addr l n → Stamp (TJ.Queue.Start l) (Fin n) K) :
    Measured (Plan (TJ.Queue.Start l) (Fin n) K) :=
  let q := orderedAddresses l n
  let r := assignPrefix (BuildMany.order l n) C p a old q.result
  let y := tagPairs (TJ.Queue.Start l) T
  ⟨⟨r.result,y.result⟩,q.time+r.time+y.time+steps [.write]⟩

omit [Field K] in
theorem launch_exact (l : List V) (n : ℕ) (C : Board (Addr l n) K)
    (p : TJ.Queue.Start l) (a : Finset (Fin n)) (T : List (Fin n × Fin n))
    (old : Addr l n → Stamp (TJ.Queue.Start l) (Fin n) K) :
    let y := launch l n C p a T old
    let o := BuildMany.order l n
    y.result.keys = o.key ∧ y.result.classes = TJ.Queue.unify p ∧
      y.result.names = symbols C ∧ y.result.initial = univ ∧
      y.result.active = Lane.push _ a ∧ y.result.pairs = Lane.tags _ T ∧
      y.time = TJ.Queue.startup o T := by
  let o := BuildMany.order l n
  have v := assignPrefix_exact o C p a old o.axis.indices
  have u : (assignPrefix o C p a old o.axis.indices).result = initStamp o C p a :=
    funext fun i => v.1 i (o.axis.contains i)
  have w : (assignPrefix o C p a old o.axis.indices).time = 2 + o.axis.len*29 := v.2
  simp only [launch,orderedAddresses_exact,tagPairs_exact]
  change let r := assignPrefix o C p a old o.axis.indices
         let y := Plan.mk r.result (Lane.tags (TJ.Queue.Start l) T)
         y.keys = o.key ∧ y.classes = TJ.Queue.unify p ∧
         y.names = symbols C ∧ y.initial = univ ∧ y.active = Lane.push _ a ∧
         True ∧ 4+o.axis.len*6+r.time+(2+T.length*13)+steps [.write] = TJ.Queue.startup o T
  simp only [u,w]
  refine ⟨rfl,rfl,rfl,?_,?_,trivial,?_⟩
  · ext i
    simp [Plan.initial,initStamp]
  · ext i
    simp [Plan.active,initStamp,marked_iff]
  simp only [TJ.Queue.startup,steps,List.length_cons,List.length_nil]
  omega

end
end FastLDMI.Audit.Sites
