import FastLDMI.Numeric.Collapse
import FastLDMI.Numeric.Select

/-!
# Suppressing empty degree-two positions in one scan

The implementation scans the stable edge table to find the two neighbours.
Only surviving positions can be queried later, and suppression preserves
all their degrees and terminal counts.
-/

namespace FastLDMI.Numeric.Tree

open Finset

variable {T V : Type} [DecidableEq V]

def seek (s : Finset V) (order : List V) :=
  order.find? (fun v => decide (v ∈ s))

theorem seek_hit {s : Finset V} {order : List V}
    (all : ∀ v, v ∈ order) (pos : 0 < s.card) : ∃ v ∈ s, seek s order = some v := by
  unfold seek
  cases h : order.find? (fun v => decide (v ∈ s)) with
  | some v => exact ⟨v,by simpa using (List.find?_some h),rfl⟩
  | none =>
    obtain ⟨v,hv⟩ := card_pos.mp pos
    exact False.elim ((List.find?_eq_none.mp h v (all v)) (decide_eq_true hv))

variable (B : Tree T V) (U : Finset T)

abbrev Vacant (v : V) := B.degree v = 2 ∧ B.number U v = 0

def prune (order : List V) (v : V) :=
  if v ∈ B.verts ∧ B.Vacant U v then
    let a := B.incident v
    match seek a order with
    | none => B
    | some e =>
      match seek (a.erase e) order with
      | none => B
      | some f => B.suppress v e f
  else B

def pruneAll (order : List V) :=
  order.foldl (fun C v => C.prune U order v) B

def normalize (order : List V) := (B.collapseAll order).pruneAll U order

structure Pruned (C : Tree T V) (U : Finset T) (visited : List V) : Prop
    extends B.Preserved C U where
  positive : C.Positive
  verts : ∀ v, v ∈ C.verts ↔ v ∈ B.verts ∧ (v ∈ visited → ¬ B.Vacant U v)
  same : ∀ v ∈ C.verts, C.degree v = B.degree v ∧ C.number U v = B.number U v

variable {B U} {C D : Tree T V} {order vs ws : List V} {v : V}

theorem prune_spec (s : B.Shape) (p : B.Positive) (all : ∀ v, v ∈ order)
    (mem : v ∈ B.verts) (vac : B.Vacant U v) :
    ∃ e f, B.Junction U v e f ∧ B.prune U order v = B.suppress v e f := by
  have card : (B.incident v).card = 2 := vac.1
  obtain ⟨e,he,se⟩ := seek_hit all (s:=B.incident v) (by omega)
  obtain ⟨f,hf,sf⟩ := seek_hit all (s:=(B.incident v).erase e)
    (by rw [card_erase_of_mem he]; omega)
  obtain ⟨ne,hf⟩ := mem_erase.mp hf
  have inc : B.incident v = {e,f} := by
    symm
    exact eq_of_subset_of_card_le (by grind) (by simp [card,Ne.symm ne])
  refine ⟨e,f,⟨s,p,Ne.symm ne,inc,vac.2⟩,?_⟩
  simp [prune,mem,vac,se,sf]

theorem pruned_one (s : B.Shape) (o : B.OddCuts U) (p : B.Positive)
    (all : ∀ v, v ∈ order) (v : V) :
    B.Pruned (B.prune U order v) U [v] := by
  by_cases h : v ∈ B.verts ∧ B.Vacant U v
  · obtain ⟨e,f,j,eq⟩ := prune_spec s p all h.1 h.2
    rw [eq]
    refine ⟨⟨j.reduced_shape,j.odd o,j.equiv,erase_subset ..⟩,j.positive,?_,?_⟩
    · intro w
      change w ∈ B.verts.erase v ↔ _
      rw [mem_erase,List.mem_singleton]
      grind
    · intro w hw
      exact j.kept (mem_erase.mp hw).1
  · rw [prune,if_neg h]
    refine ⟨Preserved.refl s o,p,?_,fun _ _ => ⟨rfl,rfl⟩⟩
    intro w
    rw [List.mem_singleton]
    grind

theorem Pruned.append (a : B.Pruned C U vs) (b : C.Pruned D U ws) :
    B.Pruned D U (vs++ws) := by
  refine ⟨a.toPreserved.trans b.toPreserved,b.positive,?_,?_⟩
  · intro v
    have vac : v ∈ C.verts → (C.Vacant U v ↔ B.Vacant U v) := by
      intro hv
      obtain ⟨d,n⟩ := a.same _ hv
      rw [Vacant,d,n]
    rw [b.verts,List.mem_append]
    have := a.verts v
    tauto
  · intro v hv
    obtain ⟨d,n⟩ := b.same _ hv
    obtain ⟨d',n'⟩ := a.same _ (b.subset hv)
    exact ⟨d.trans d',n.trans n'⟩

theorem pruned_scan (s : B.Shape) (o : B.OddCuts U) (p : B.Positive)
    (all : ∀ v, v ∈ order) (vs : List V) :
    B.Pruned (vs.foldl (fun C v => C.prune U order v) B) U vs := by
  induction vs generalizing B with
  | nil =>
    exact ⟨Preserved.refl s o,p,fun _ => by simp,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons v vs ih =>
    have one := pruned_one s o p all v
    exact one.append (ih one.shape one.odd one.positive)

theorem pruned (s : B.Shape) (o : B.OddCuts U) (p : B.Positive)
    (all : ∀ v, v ∈ order) : B.Pruned (B.pruneAll U order) U order :=
  pruned_scan s o p all order

theorem Pruned.reduced (q : B.Pruned C U order) (all : ∀ v, v ∈ order) :
    C.Reduced U := by
  intro v hv d n
  obtain ⟨d',n'⟩ := q.same _ hv
  exact ((q.verts _).mp hv).2 (all _) ⟨d'.symm.trans d,n'.symm.trans n⟩

structure Normalized (B C : Tree T V) (U : Finset T) (order : List V) : Prop where
  old : B.Shape
  all : ∀ v, v ∈ order
  collapse : B.Collapsed (B.collapseAll order) U order
  prune : (B.collapseAll order).Pruned C U order

theorem normalized (s : B.Shape) (o : B.OddCuts U) (all : ∀ v, v ∈ order) :
    B.Normalized (B.normalize U order) U order := by
  have a := collapsed s o order
  exact ⟨s,all,a,pruned a.shape a.odd (a.positive all) all⟩

namespace Normalized

variable (a : B.Normalized C U order)
include a

theorem kept : B.Preserved C U := a.collapse.toPreserved.trans a.prune.toPreserved

theorem reduced : C.Reduced U := a.prune.reduced a.all

theorem ready (ev : U.card % 2 = 0) (live : 0 < U.card) : C.Ready U :=
  ⟨a.kept.shape,ev,a.kept.odd,a.prune.positive,a.reduced,live⟩

theorem drop : C.verts.card + B.zeroEdges.card ≤ B.verts.card := by
  rw [← a.collapse.count a.old a.all]
  exact Nat.add_le_add_right (card_le_card a.prune.subset) _

end Normalized
end FastLDMI.Numeric.Tree
