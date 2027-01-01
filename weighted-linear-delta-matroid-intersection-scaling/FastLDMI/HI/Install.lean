import FastLDMI.HI.Claim

/-!
# Verifying the forest after assigning a block

The common proof transports every unaffected block, as well as all
old quiet rows and all previous high-label witnesses. It remains local
to certify the new block and the labels created by this operation.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g x y u v : V T I R} {P Q H X : Finset (V T I R)}
    {G : Frame T I R K} {s : Finset I} {k : Finset R}

structure Install (B C : Board T I R K) (H : Finset (V T I R))
    (e a : V T I R) (d : ℕ) : Prop where
  advance : Advance B C d
  claim : Claim B C H e a
  gates : ∀ f ∈ B.heads, f ∉ H → Gate C.matrix C.rank (B.parent f) f (B.block f)
  tips : ∀ j ∈ C.used, j ∉ B.used → tip j ∈ C.assigned ∧ tip j ∉ C.active ∧
    ∀ i, Edge C.matrix (tip j) i → i ∈ H

structure Born (B C : Board T I R K) (H : Finset (V T I R))
    (e a : V T I R) (d : ℕ) : Prop where
  shape : Bare e H ∨ Grown e H
  above : ∀ i ∈ H, i ≠ e → C.rank a < C.rank i
  gate : Gate C.matrix C.rank a e H
  parent : a ∈ B.active
  early : 2 * B.level a < d
  routes : ∀ u ∈ H, u ∈ C.active → ∃ S ⊆ H, Trace C.toFrame d C.used a e u S
  quiet : ∀ i ∈ H, i ≠ e → i ∉ B.assigned → i ∉ C.active →
    ∀ j, Edge C.matrix i j → j ∈ H
  high : ∀ i ∈ H, i ≠ e → i ∉ B.assigned → d+1 < 2 * C.level i →
    ∃ j ∈ H, j ∈ C.assigned ∧ Edge C.matrix j i ∧ C.level i + C.level j ≤ d

namespace Install
variable (h : Install B C H e a d)
include h

theorem old_block (hf : f ∈ B.heads) (n : f ∉ H) : C.block f = B.block f :=
  h.claim.old n (h.advance.old.outer _ hf).fixed (B.mem_head.mp hf).1

theorem out (hf : f ∈ B.heads) (n : f ∉ H) (hi : x ∈ B.block f) : x ∉ H := by
  intro m
  have sub := h.advance.old.outer _ hf
  have l := h.claim.coarsen x m (B.mem_block.mp hi).1
  rw [(B.mem_block.mp hi).2] at l
  exact n (l sub.link.entrance)

theorem retain (hf : f ∈ B.heads) (n : f ∉ H) : Outer C d f := by
  have m := h.advance
  have cl := h.claim
  have fr := m.old
  have o := fr.outer _ hf
  have eq := h.old_block hf n
  have pre := cl.parent n
  have gate := h.gates _ hf n
  have late := fun i hi ne => m.late hf (x := i) hi ne
  have parent := fr.live o.parent
  constructor
  · rw [eq]; exact o.shape
  · rw [eq]; exact fun _ hi ne => cl.kept (o.contents _ hi ne)
  · rw [eq,pre]; exact late
  · rwa [eq,pre]
  · rw [pre]; exact cl.promote o.parent
  · rw [pre,m.level _ parent]; exact o.early
  rw [eq,pre]
  intro u hi act
  have old : u ∈ B.active := by
    by_contra bad
    exact h.out hf n hi (mem_of_mem_erase (cl.rest _ act bad).1)
  obtain ⟨S,s,w⟩ := m.route hf gate late (m.level _ parent) (m.support _ parent) hi old
  refine ⟨S,s,w.road,?_,w.data⟩
  intro j used miss i mem
  by_cases was : j ∈ B.used
  · exact w.closed _ was miss _ mem
  by_contra contact
  exact h.out hf n (s mem) ((h.tips _ used was).2.2 i contact)

theorem entry (w : Born B C H e a d) : Outer C d e := by
  have p := h.claim
  have eq := p.room h.advance.old
  constructor
  · rw [eq]; exact w.shape
  · rw [eq,p.mark]
    exact fun _ hi ne => mem_union_right _ (mem_erase.mpr ⟨ne,hi⟩)
  · rw [eq,p.name]; exact w.above
  · rw [eq,p.name]; exact w.gate
  · rw [p.name]; exact p.promote w.parent
  · rw [p.name,h.advance.level _ (h.advance.old.live w.parent)]; exact w.early
  rw [eq,p.name]; exact w.routes

theorem forest (w : Born B C H e a d) : Forest C d := by
  have p := h.claim
  have m := h.advance
  have old := m.old
  refine ⟨m.alt,m.ranks,m.order,m.later,p.live old,p.labelled old,p.single old,?_,
    fun _ => p.names_ok old,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨r,l,k⟩ := old.roots t
    exact ⟨p.promote r,(m.level _ (old.live r)).trans l,(m.support _ (old.live r)).trans k⟩
  · intro f mem
    rw [p.heads] at mem
    rcases mem_insert.mp mem with rfl|k
    · exact h.entry w
    exact h.retain (mem_sdiff.mp k).1 (mem_sdiff.mp k).2
  · intro i hi na j hit
    by_cases was : i ∈ B.assigned
    · have no : i ∉ B.active := fun bad => na (p.promote bad)
      rw [Edge,m.fixed _ was no] at hit
      exact p.union (old.marked was) (old.quiet _ was no _ hit)
    obtain ⟨ne,mem⟩ := mem_erase.mp (p.newly hi was)
    rw [p.member mem,p.room old]
    exact w.quiet _ mem ne was na j hit
  · intro j hj
    by_cases used : j ∈ B.used
    · obtain ⟨lab,no⟩ := old.tips j used
      exact ⟨p.kept lab,mt (p.old_active lab).mp no⟩
    obtain ⟨lab,no,_⟩ := h.tips j hj used
    exact ⟨lab,no⟩
  intro i hi lt
  by_cases was : i ∈ B.assigned
  · rw [m.level _ was] at lt
    obtain ⟨j,hj,lab,hit,sum⟩ := old.high _ was lt
    exact ⟨j,p.union (old.marked was) hj,p.kept lab,
      by rw [Edge,← m.unchanged _ lab _ was]; exact hit,
      by rw [m.level _ was,m.level _ lab]; exact sum⟩
  obtain ⟨ne,mem⟩ := mem_erase.mp (p.newly hi was)
  rw [p.member mem,p.room old]
  exact w.high _ mem ne was lt

end Install
end FastLDMI.HI
