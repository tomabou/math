import FastLDMI.Blocking.Pipe.Tier.LiteMinimum

/-! Color stamps for a closure. The set of touched labels and its minimum are constructed in a single linear traversal. -/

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

theorem lower_cluster (g : Scheme T H φ A) (h : U ⊆ T) :
    lowest (cluster T φ U) = lowest (U.image φ) := by
  cases e : lowest (U.image φ) with
  | none =>
    rw [lowest_none] at e ⊢
    simp [cluster,e]
  | some i =>
    obtain ⟨w,v⟩ := lowest_iff.mp e
    obtain ⟨j,m,rfl⟩ := mem_image.mp w
    obtain ⟨p,t,_⟩ := g.roots j (h m)
    refine lowest_iff.mpr ⟨in_cluster.mpr ⟨p,t.symm ▸ w⟩,?_⟩
    intro a b
    exact (v _ (in_cluster.mp b).2).trans (g.roots _ (in_cluster.mp b).1).2.2

variable {l : List I}

def stamp (φ : I → I) (U : Finset I) : List I → Finset I × Option I
  | [] => (∅,none)
  | i::is =>
    let z := stamp φ U is
    if i ∈ U then (insert (φ i) z.1,earlier (some (φ i)) z.2) else z

theorem lowest_unit (i : I) : lowest ({i} : Finset I) = some i :=
  lowest_iff.mpr ⟨mem_singleton_self _,fun _ m => (mem_singleton.mp m).ge⟩

theorem stamp_eq (φ : I → I) (U : Finset I) (l : List I) :
    stamp φ U l = ((l.toFinset ∩ U).image φ,lowest ((l.toFinset ∩ U).image φ)) := by
  induction l with
  | nil => simp [stamp,lowest]
  | cons a l ih =>
    rw [stamp,ih,List.toFinset_cons]
    dsimp only
    by_cases h : a ∈ U
    · rw [if_pos h,insert_inter_of_mem h,image_insert,←singleton_union,lower_union,lowest_unit]
    rw [if_neg h,insert_inter_of_notMem h]

theorem stamp_subset [Fintype I] (o : Arms.Dag.Order I) (g : Scheme T H φ A)
    (h : U ⊆ H) :
    stamp φ U (entries o H) = (U.image φ,lowest (cluster T φ U)) := by
  rw [stamp_eq,entries_set,inter_eq_right.mpr h,lower_cluster g (h.trans g.later)]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

