import FastLDMI.Numeric.Suppress

/-!
# Contraction of every zero-length edge in one scan

Edge indices stay fixed. A vertex incident only to strictly positive
lengths has the same terminals and incident edges throughout the scan.
-/

namespace FastLDMI.Numeric.Tree

open Finset
variable {T V : Type} [DecidableEq V] (B : Tree T V)

def zeroEdges := B.edges.filter fun e => B.len e = 0

def collapse (e : V) : Tree T V :=
  if e ∈ B.zeroEdges then B.contract e (B.src e) (B.dst e) else B

def collapseAll (order : List V) := order.foldl collapse B

def Clean (v : V) : Prop := ∀ e ∈ B.incident v, 0 < B.len e

structure Preserved (C : Tree T V) (U : Finset T) : Prop where
  shape : C.Shape
  odd : C.OddCuts U
  equiv : B.Equivalent C U
  subset : C.verts ⊆ B.verts

structure Collapsed (C : Tree T V) (U : Finset T) (order : List V) : Prop
    extends B.Preserved C U where
  lengths : C.len = B.len
  edges : ∀ f, f ∈ C.edges ↔ f ∈ B.edges ∧ (f ∈ order → 0 < B.len f)
  keep : ∀ v ∈ B.verts, B.Clean v → v ∈ C.verts ∧ C.incident v = B.incident v ∧
    C.number U v = B.number U v

variable {B} {C D : Tree T V} {U : Finset T} {e : V}

omit [DecidableEq V] in
theorem Preserved.refl (s : B.Shape) (o : B.OddCuts U) : B.Preserved B U :=
  ⟨s,o,Equivalent.refl _ _,Subset.refl _⟩

omit [DecidableEq V] in
theorem Preserved.trans (p : B.Preserved C U) (q : C.Preserved D U) : B.Preserved D U :=
  ⟨q.shape,q.odd,p.equiv.trans q.equiv,q.subset.trans p.subset⟩

theorem collapsed_one (s : B.Shape) (o : B.OddCuts U) (e : V) :
    B.Collapsed (B.collapse e) U [e] := by
  unfold collapse
  split
  next hit =>
    obtain ⟨he,zero⟩ := mem_filter.mp hit
    have h : B.Link e (B.src e) (B.dst e) := ⟨s,he,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨⟨h.contracted,h.odd o,h.equiv zero U,erase_subset ..⟩,rfl,?_,?_⟩
    · intro f
      rw [mem_edges,List.mem_singleton]
      grind
    · intro v hv clean
      have miss : ¬B.touches v e := by
        intro t
        have := clean e ((B.mem_incident _ _).mpr ⟨he,t⟩)
        omega
      have fst : v ≠ B.src e := fun a => miss (Or.inl a.symm)
      have snd : v ≠ B.dst e := fun a => miss (Or.inr a.symm)
      refine ⟨mem_contracted.mpr ⟨fst,hv⟩,?_,Link.number_away U fst snd⟩
      ext f
      rw [mem_incident,mem_edges,mem_incident,away _ _ _ _ _ fst snd]
      grind
  next idle =>
    have epos : e ∈ B.edges → 0 < B.len e := fun h =>
      Nat.pos_of_ne_zero (fun z => idle (mem_filter.mpr ⟨h,z⟩))
    refine ⟨Preserved.refl s o,rfl,?_,fun _ hv _ => ⟨hv,rfl,rfl⟩⟩
    intro f
    rw [List.mem_singleton]
    grind

theorem Collapsed.append {es fs : List V} (a : B.Collapsed C U es)
    (b : C.Collapsed D U fs) : B.Collapsed D U (es++fs) := by
  refine ⟨a.toPreserved.trans b.toPreserved,b.lengths.trans a.lengths,?_,?_⟩
  · intro f
    rw [b.edges,a.edges,a.lengths,List.mem_append]
    tauto
  · intro v hv h
    obtain ⟨m,s,n⟩ := a.keep v hv h
    have clean : C.Clean v := by
      intro e he
      rw [s] at he
      rw [a.lengths]
      exact h _ he
    obtain ⟨m',s',n'⟩ := b.keep v m clean
    exact ⟨m',s'.trans s,n'.trans n⟩

theorem collapsed (s : B.Shape) (o : B.OddCuts U) (es : List V) :
    B.Collapsed (B.collapseAll es) U es := by
  induction es generalizing B with
  | nil =>
    exact ⟨Preserved.refl s o,rfl,fun _ => by simp [collapseAll],
      fun _ hv _ => ⟨hv,rfl,rfl⟩⟩
  | cons e es ih =>
    have one := collapsed_one s o e
    exact one.append (ih one.shape one.odd)

namespace Collapsed

variable {es : List V} (a : B.Collapsed C U es)

include a

theorem positive (all : ∀ e, e ∈ es) : C.Positive := by
  intro f hf
  rw [a.lengths]
  exact ((a.edges f).mp hf).2 (all f)

theorem count (s : B.Shape) (all : ∀ e, e ∈ es) :
    C.verts.card + B.zeroEdges.card = B.verts.card := by
  have e : C.edges = B.edges \ B.zeroEdges := by
    ext f
    rw [a.edges,mem_sdiff,zeroEdges,mem_filter]
    have := all f
    grind
  have size := a.shape.size
  have old := s.size
  have sub : B.zeroEdges ⊆ B.edges := filter_subset ..
  rw [e,card_sdiff_of_subset sub] at size
  have := card_le_card sub
  omega

end Collapsed
end FastLDMI.Numeric.Tree
