import FastLDMI.Numeric.Contract

/-!
# Physical invariants preserved by contracting a zero-length edge

After contraction, all surviving cut rows still separate exactly the same
terminal positions. Thus the sum of lengths and every two-terminal distance
are preserved. The degree and multiplicity formulas also apply when the
removed vertex has no terminals and degree two.
-/

namespace FastLDMI.Numeric.Tree

open Finset

variable {T V : Type} (B : Tree T V)

def lengthSum := ∑ e ∈ B.edges, B.len e

def metric (x y : V) := ∑ e ∈ B.edges, if B.split e x y then B.len e else 0

def distance (i j : T) := B.metric (B.pos i) (B.pos j)

structure Equivalent (C : Tree T V) (U : Finset T) : Prop where
  lengths : B.lengthSum = C.lengthSum
  distances : ∀ i ∈ U, ∀ j ∈ U, B.distance i j = C.distance i j

variable {B} {U : Finset T} {C D : Tree T V} {e f u v w x y : V}

theorem Equivalent.refl (B : Tree T V) (U : Finset T) : B.Equivalent B U :=
  ⟨rfl,fun _ _ _ _ => rfl⟩

theorem Equivalent.trans (a : B.Equivalent C U) (b : C.Equivalent D U) :
    B.Equivalent D U :=
  ⟨a.lengths.trans b.lengths,fun i hi j hj => (a.distances i hi j hj).trans (b.distances i hi j hj)⟩

theorem metric_self (B : Tree T V) (v : V) : B.metric v v = 0 := by
  simp [metric,split]

theorem metric_eq {i j : T} (e : B.pos i = B.pos j) : B.distance i j = 0 := by
  rw [distance,e,metric_self]

theorem Shape.metric_pos (s : B.Shape) (pos : B.Positive) (hx : x ∈ B.verts)
    (hy : y ∈ B.verts) (ne : x ≠ y) : 0 < B.metric x y := by
  obtain ⟨e,⟨a,_,b⟩,_⟩ := s.route x hx y hy ne
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨e,a,by rw [if_pos b]; exact pos e a⟩

variable [DecidableEq V]

namespace Link

variable (h : B.Link e u v)
include h

theorem equiv (zero : B.len e = 0) (U : Finset T) : B.Equivalent (B.contract e u v) U := by
  constructor
  · change (∑ f ∈ B.edges, B.len f) = ∑ f ∈ B.edges.erase e, B.len f
    rw [← sum_erase_add _ _ h.edge,zero,add_zero]
  · intro i _ j _
    unfold distance metric
    rw [← sum_erase_add _ _ h.edge,zero,ite_self,add_zero]
    apply sum_congr rfl
    intro f hf
    have k : f ∈ (B.contract e u v).edges := hf
    change _ = if B.split f (redirect u v (B.pos i)) (redirect u v (B.pos j)) then B.len f else 0
    unfold split
    rw [h.remap k,h.remap k]

theorem odd (o : B.OddCuts U) : (B.contract e u v).OddCuts U := by
  intro f hf pos
  have eq : (fun i => (B.contract e u v).side f ((B.contract e u v).pos i)) =
      fun i => B.side f (B.pos i) := funext (fun i => h.remap hf _)
  have eq' (i : T) : (B.contract e u v).side f ((B.contract e u v).pos i) = B.side f (B.pos i) :=
    congrFun eq i
  simp only [eq']
  exact o f (mem_edges.mp hf).2 pos

theorem degree_away (hu : x ≠ u) (hv : x ≠ v) :
    (B.contract e u v).degree x = B.degree x := by
  have eq : (B.contract e u v).incident x = B.incident x := by
    ext f
    rw [mem_incident,mem_incident,mem_edges,away _ _ _ _ _ hu hv]
    have := h.ends
    unfold touches
    grind
  rw [degree,eq]; rfl

theorem degree_kept :
    (B.contract e u v).degree v + 2 = B.degree u + B.degree v := by
  have a : e ∈ B.incident u := (B.mem_incident _ _).mpr ⟨h.edge,h.first_inc⟩
  have b : e ∈ B.incident v := (B.mem_incident _ _).mpr ⟨h.edge,h.rev.first_inc⟩
  have meet : B.incident u ∩ B.incident v = {e} := by
    ext f
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨f1,f2⟩
      rw [mem_incident] at f1 f2
      exact h.one_edge f1.1 f1.2 f2.2
    · rintro rfl; exact ⟨a,b⟩
  have eq : (B.contract e u v).incident v = (B.incident u ∪ B.incident v).erase e := by
    ext f
    simp only [mem_incident,mem_edges,at_vertex,mem_erase,mem_union]
    tauto
  have card := card_union_add_card_inter (B.incident u) (B.incident v)
  rw [meet,card_singleton] at card
  have nonempty : 0 < (B.incident u ∪ B.incident v).card := card_pos.mpr ⟨e,mem_union_left _ a⟩
  rw [degree,eq,card_erase_of_mem (mem_union_left _ a)]
  unfold degree
  omega

omit h in
theorem number_away (U : Finset T) (hu : x ≠ u) (hv : x ≠ v) :
    (B.contract e u v).number U x = B.number U x := by
  have eq : (B.contract e u v).here U x = B.here U x := by
    ext i
    simp only [mem_here,contract,redirect]
    split_ifs <;> grind
  rw [number,eq]; rfl

theorem number_kept (U : Finset T) :
    (B.contract e u v).number U v = B.number U u + B.number U v := by
  classical
  have dis : Disjoint (B.here U u) (B.here U v) := by
    have := h.diff
    rw [disjoint_left]
    simp only [mem_here]
    grind
  have eq : (B.contract e u v).here U v = B.here U u ∪ B.here U v := by
    ext i
    simp only [mem_here,contract,redirect,mem_union]
    split_ifs <;> grind
  rw [number,eq,card_union_of_disjoint dis]
  rfl

theorem merged (d : B.degree u = 2) (empty : B.number U u = 0) (ne : x ≠ u) :
    (B.contract e u v).degree x = B.degree x ∧
    (B.contract e u v).number U x = B.number U x := by
  by_cases hy : x = v
  · subst x
    have a := h.degree_kept
    have b := h.number_kept U
    omega
  · exact ⟨h.degree_away ne hy,number_away U ne hy⟩

end Link

def opposite (B : Tree T V) (v e : V) := if B.src e = v then B.dst e else B.src e

theorem Shape.link (s : B.Shape) (ef : e ∈ B.incident v) :
    B.Link e v (B.opposite v e) := by
  obtain ⟨he,t⟩ := (B.mem_incident _ _).mp ef
  refine ⟨s,he,?_⟩
  unfold touches at t
  unfold opposite
  split <;> grind

end FastLDMI.Numeric.Tree
