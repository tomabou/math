import FastLDMI.HI.Advance

/-!
# Assigning a new block

Discovery, immediate contraction and both ordinary contractions all
use the same partition update. The new identifier is its unlabelled
entrance. No other parent pointer or outside identifier is changed.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] {B C : Board T I R K} {d : ℕ}
    {a b c e f g x y u v : V T I R} {P Q H X : Finset (V T I R)}
    {G : Frame T I R K} {s : Finset I} {k : Finset R}

def Board.claim (B : Board T I R K) (G : Frame T I R K)
    (k : Finset R) (s : Finset I) (H X : Finset (V T I R)) (e a : V T I R) :
    Board T I R K :=
  { toFrame := G
    used := k
    seen := s
    assigned := B.assigned ∪ H.erase e
    active := B.active ∪ X
    owner := fun i => if i ∈ H then e else B.owner i
    parent := fun i => if i = e then a else B.parent i }

def ClosedBlock (B : Board T I R K) (H : Finset (V T I R)) :=
  ∀ i ∈ H, i ∈ B.known → B.block (B.owner i) ⊆ H

theorem ClosedBlock.union (h : ClosedBlock B P) (g : ClosedBlock B Q) : ClosedBlock B (P ∪ Q) := by
  intro i hi hi'
  rcases mem_union.mp hi with m|m
  · exact (h _ m hi').trans subset_union_left
  exact (g _ m hi').trans subset_union_right

theorem Board.closed_span (B : Board T I R K) (P : Finset (V T I R)) : ClosedBlock B (B.span P) :=
  fun _ hi _ => B.into ((B.mem_span.mp hi).2)

theorem Board.closed_single (B : Board T I R K) (e : V T I R) : ClosedBlock B (B.block e) := by
  intro i hi _
  rw [(B.mem_block.mp hi).2]

theorem closed_outside (h : Disjoint H B.known) : ClosedBlock B H :=
  fun _ hi hk => False.elim (disjoint_left.mp h hi hk)

structure Claim (B C : Board T I R K) (H : Finset (V T I R)) (e a : V T I R) : Prop where
  cover : C.known = B.known ∪ H
  coarsen : ClosedBlock B H
  terminals : ∀ t, root t ∉ H
  entry : e ∈ H
  latent : e ∉ B.assigned
  mark : C.assigned = B.assigned ∪ H.erase e
  promote : B.active ⊆ C.active
  rest : ∀ i ∈ C.active, i ∉ B.active → i ∈ H.erase e ∧ i ∉ B.assigned
  names : ∀ i, C.owner i = if i ∈ H then e else B.owner i
  links : ∀ i, C.parent i = if i = e then a else B.parent i

namespace Claim

theorem create (cover : slots (univ : Finset T) s k = B.known ∪ H)
    (coarsen : ClosedBlock B H) (terminals : ∀ t, root t ∉ H)
    (entry : e ∈ H) (latent : e ∉ B.assigned)
    (extra : X ⊆ H.erase e) (fresh : Disjoint X B.assigned) :
    Claim B (B.claim G k s H X e a) H e a := by
  refine ⟨cover,coarsen,terminals,entry,latent,rfl,subset_union_left,?_,
    fun _ => rfl,fun _ => rfl⟩
  intro i hi m
  have t := (mem_union.mp hi).resolve_left m
  exact ⟨extra t,disjoint_left.mp fresh t⟩

variable (h : Claim B C H e a)
include h

theorem within : H ⊆ C.known := by rw [h.cover]; exact subset_union_right

theorem enters : e ∈ C.heads := by
  rw [Board.mem_head,h.mark]
  exact ⟨h.within h.entry,by simp [h.latent]⟩

theorem heads : C.heads = insert e (B.heads \ H) := by
  ext i
  rw [Board.mem_head,h.cover,h.mark,mem_insert,mem_sdiff,Board.mem_head]
  have a := h.latent
  have b := h.entry
  simp only [mem_union,mem_erase]
  grind

theorem kept (hi : x ∈ B.assigned) : x ∈ C.assigned := by
  rw [h.mark]
  exact mem_union_left _ hi

theorem old_active (hi : x ∈ B.assigned) : x ∈ C.active ↔ x ∈ B.active := by
  refine ⟨fun a => ?_,fun z => h.promote z⟩
  by_contra bad
  exact (h.rest _ a bad).2 hi

theorem newly (hi : x ∈ C.assigned) (no : x ∉ B.assigned) : x ∈ H.erase e := by
  rw [h.mark] at hi
  exact (mem_union.mp hi).resolve_left no

theorem member (hi : x ∈ H) : C.owner x = e := by rw [h.names,if_pos hi]

theorem other (hi : x ∉ H) : C.owner x = B.owner x := by rw [h.names,if_neg hi]

theorem name : C.parent e = a := by rw [h.links,if_pos rfl]

theorem parent (n : f ∉ H) : C.parent f = B.parent f :=
  by rw [h.links,if_neg (show f ≠ e from by have := h.entry; grind)]

theorem union (hi : x ∈ B.known) (hy : y ∈ B.block (B.owner x)) :
    y ∈ C.block (C.owner x) := by
  obtain ⟨known,eq⟩ := B.mem_block.mp hy
  have seq : x ∈ H ↔ y ∈ H :=
    ⟨fun hx => h.coarsen _ hx hi hy,
     fun hy => h.coarsen _ hy known (B.mem_block.mpr ⟨hi,eq.symm⟩)⟩
  rw [Board.mem_block,h.cover,h.names,h.names,eq]
  exact ⟨mem_union_left _ known,by simp only [seq]⟩

theorem old (hn : f ∉ H) (hf : B.owner f = f) (hk : f ∈ B.known) :
    C.block f = B.block f := by
  have ne : e ≠ f := by have := h.entry; grind
  ext i
  rw [Board.mem_block,Board.mem_block,h.cover,h.names]
  by_cases hi : i ∈ H
  · rw [if_pos hi]
    refine iff_of_false (fun m => ne m.2) (fun m => ?_)
    exact hn (h.coarsen _ hi m.1 (B.mem_block.mpr ⟨hk,hf.trans m.2.symm⟩))
  simp [hi]

variable [Field K] (fr : Forest B d)
include fr

theorem live : C.active ⊆ C.assigned := by
  intro i hi
  by_cases was : i ∈ B.active
  · exact h.kept (fr.live was)
  rw [h.mark]
  exact mem_union_right _ (h.rest _ hi was).1

theorem labelled : C.assigned ⊆ C.known := by
  rw [h.mark,h.cover]
  exact union_subset_union fr.marked (erase_subset ..)

theorem room : C.block e = H := by
  ext i
  constructor
  · intro hi
    by_contra n
    obtain ⟨m,eq⟩ := C.mem_block.mp hi
    rw [h.cover] at m
    rw [h.other n] at eq
    have was := (mem_union.mp m).resolve_right n
    rcases fr.named _ was with ⟨t,rfl⟩|l
    · rw [fr.terminal] at eq
      exact h.terminals t (eq.symm ▸ h.entry)
    rw [eq] at l
    have k := fr.outer _ l
    exact n (h.coarsen _ h.entry (B.mem_head.mp l).1 (B.mem_block.mpr ⟨was,eq.trans k.fixed.symm⟩))
  exact fun m => C.mem_block.mpr ⟨h.within m,h.member m⟩

theorem names_ok (hi : x ∈ C.known) : AtRoot x ∨ C.owner x ∈ C.heads := by
  by_cases m : x ∈ H
  · rw [h.member m]; exact .inr h.enters
  rw [h.cover] at hi
  have was := (mem_union.mp hi).resolve_right m
  rcases fr.named _ was with l|l
  · exact .inl l
  have no : B.owner x ∉ H := by
    intro bad
    exact m (h.coarsen _ bad (B.mem_head.mp l).1
      (B.mem_block.mpr ⟨was,(fr.outer _ l).fixed.symm⟩))
  rw [h.other m,h.heads]
  exact .inr (mem_insert_of_mem (mem_sdiff.mpr ⟨l,no⟩))

theorem single (t : T) : C.block (root t) = {root t} :=
  (h.old (h.terminals t) (fr.terminal t) (fr.marked (fr.live (fr.roots t).1))).trans (fr.single t)

end Claim
end FastLDMI.HI
