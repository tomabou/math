import FastLDMI.HI.Sparse

/-!
# Contact barriers created by a new bud and tip

Before insertion, c is the first label touching H. Afterwards its
only contact with the new block is the bud. The new tip immediately
follows c and replaces c as the first parent of each branch.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j r u v : V T I R} {H X Y : Finset (V T I R)}
    {p : V T I R → V T I R}

structure Raised (B C : Board T I R K) (d : ℕ) (H X : Finset (V T I R))
    (b r c g f : V T I R) (p : V T I R → V T I R) : Prop where
  patch : Sparse B C H X b r c g
  layout : Layout B C d X {r} c f p
  early : 2 * B.level c < d
  inner : ∀ i ∈ H, i ∈ X ∨ i ∈ B.assigned ∧ B.rank c < B.rank i
  first : ∀ i ∈ H, ∀ j ∈ B.assigned, Edge B.matrix j i → B.rank c ≤ B.rank j
  invisible : b ∉ C.assigned

namespace Raised
variable (h : Raised B C d H X b r c g f p)
include h

theorem assigned : c ∈ B.assigned := h.layout.old.live h.patch.parent
theorem mutation : Mutation B C X {r} := h.patch.mutation h.layout.old h.layout.oldX
theorem advance : Advance B C d := h.layout.advance h.mutation
theorem later : C.rank c < C.rank r := h.layout.next (mem_singleton_self _)
theorem active : r ∈ C.assigned := h.layout.assignedY (mem_singleton_self _)
theorem same : C.level r = B.level c := (h.layout.tip r (mem_singleton_self _)).2

theorem low (hi : i ∈ C.assigned → d ≤ 2 * C.level i) : C.rank r < C.rank i := by
  by_cases lab : i ∈ C.assigned
  · by_contra! le
    have l := h.layout.order lab h.active le
    rw [h.same] at l
    have := h.early
    have := hi lab
    omega
  exact h.layout.later h.active lab

theorem bound (hi : i ∈ H) : C.rank r < C.rank i := by
  rcases h.inner _ hi with m|⟨a,b⟩
  · exact h.low (fun _ => h.layout.high _ m)
  exact h.layout.inserted (mem_singleton_self _) a b

theorem before (le : C.rank j ≤ C.rank r) (ne : j ≠ r) :
    j ∈ B.assigned ∧ B.rank j ≤ B.rank c := by
  have lab : j ∈ C.assigned := by
    by_contra bad
    exact (h.layout.later h.active bad).not_ge le
  rw [h.layout.assigned] at lab
  rcases mem_union.mp lab with a|a
  · rcases mem_union.mp a with k|k
    · exact ⟨k,le_of_not_gt (fun lt =>
        (h.layout.inserted (mem_singleton_self _) k lt).not_ge le)⟩
    exact False.elim ((h.low (fun _ => h.layout.high _ k)).not_ge le)
  exact False.elim (ne (mem_singleton.mp a))

theorem strict (hi : i ∈ H) (hit : Edge C.matrix j i) (ne : j ≠ r) :
    C.rank r < C.rank j := by
  by_contra! le
  obtain ⟨lab,w⟩ := h.before le ne
  have prior := h.patch.changed hi (h.layout.old.marked lab) hit
  have eq := h.layout.old.ranks (le_antisymm w (prior.elim
    (h.first _ hi _ lab) (h.first _ h.patch.ins.inner _ lab)))
  subst j
  obtain ⟨ib,ir⟩ := h.patch.inner hi
  obtain ⟨cb,cr⟩ := h.patch.original (h.layout.old.marked h.assigned)
  exact h.patch.alt.flip hit (by rw [h.patch.table,h.patch.ins.removed cb cr ib ir hi])

theorem only (hi : i ∈ H) (hit : Edge C.matrix j i) (le : C.rank j ≤ C.rank r) :
    j = r ∧ Edge B.matrix c i := by
  have eq : j = r := by_contra fun ne => (h.strict hi hit ne).not_ge le
  subst j
  obtain ⟨ib,ir⟩ := h.patch.inner hi
  exact ⟨rfl,((h.patch.tip_edge ib ir).mp hit).2⟩

theorem bud_gate : Gate C.matrix C.rank c b (insert b (insert r H)) := by
  have s := h.patch
  have act := h.layout.old.marked h.assigned
  obtain ⟨cb,cr⟩ := s.original act
  have exist : Edge C.matrix c b := s.alt.flip
    (by rw [Edge,s.table,s.ins.parent cb cr]; exact one_ne_zero)
  have unique : ∀ i ∈ insert b (insert r H), ∀ j, Edge C.matrix j i → C.rank j ≤ C.rank c →
      j = c ∧ i = b := by
    intro i mem j contact le
    have lt := le.trans_lt h.later
    obtain ⟨lab,m⟩ := h.before lt.le (fun eq => lt.ne (congrArg C.rank eq))
    rcases mem_insert.mp mem with rfl|k
    · obtain ⟨jb,jr⟩ := s.original (h.layout.old.marked lab)
      have hit := ((s.bud_edge jb jr).mp (s.alt.flip contact)).2
      exact ⟨h.layout.old.ranks (le_antisymm m
        (h.first _ s.ins.inner _ lab (s.ins.alt.flip hit))),rfl⟩
    rcases mem_insert.mp k with rfl|m
    · rcases s.tip_shut (s.alt.flip contact) with eq|pair
      · exact False.elim (s.bud (eq ▸ h.layout.old.marked lab))
      exact False.elim (disjoint_left.mp h.layout.oldX lab pair.2)
    exact False.elim (lt.ne (congrArg C.rank (h.only m contact lt.le).1))
  refine ⟨mem_insert_self ..,exist,?_,unique⟩
  intro i hi j hit
  by_contra! lt
  exact lt.ne (congrArg C.rank (unique _ hi _ hit lt.le).1)

theorem bud_above (hi : i ∈ insert b (insert r H)) (ne : i ≠ b) : C.rank c < C.rank i := by
  rcases mem_insert.mp ((mem_insert.mp hi).resolve_left ne) with rfl|m
  · exact h.later
  exact h.later.trans (h.bound m)

theorem tip_gate (he : e ∈ B.heads) (sub : B.block e ⊆ H) (eq : B.parent e = c) :
    Gate C.matrix C.rank r e (B.block e) := by
  have old := (h.layout.old.outer _ he).link
  rw [eq] at old
  obtain ⟨eb,er⟩ := h.patch.inner (sub old.entrance)
  refine ⟨old.entrance,(h.patch.tip_edge eb er).mpr ⟨sub old.entrance,old.edge⟩,?_,?_⟩
  · intro i hi j hit
    by_contra! lt
    exact lt.ne (congrArg C.rank (h.only (sub hi) hit lt.le).1)
  intro i hi j hit le
  obtain ⟨e,contact⟩ := h.only (sub hi) hit le
  exact ⟨e,(old.exactHit _ hi _ contact le_rfl).2⟩

theorem inner_gate (he : e ∈ B.heads) (mem : e ∈ H) (lt : B.rank c < B.height e) :
    Gate C.matrix C.rank (B.parent e) e (B.block e) := by
  have gate := (h.layout.old.outer _ he).link
  have off : B.matrix c e = 0 := by
    by_contra bad
    exact lt.not_ge (gate.limit _ gate.entrance _ bad)
  obtain ⟨eb,er⟩ := h.patch.inner mem
  apply h.advance.gate he
  · intro j hj
    obtain ⟨jb,jr⟩ := h.patch.original (h.layout.old.marked hj)
    rw [h.patch.table]
    exact h.patch.ins.fixed jb jr eb er
      (h.patch.nohit (disjoint_left.mp h.layout.oldX hj)) (fun _ => off)
  intro j no hit lab
  rw [h.layout.assigned] at lab
  rcases mem_union.mp lab with m|m
  · exact h.layout.high _ ((mem_union.mp m).resolve_left no)
  rw [mem_singleton.mp m] at hit
  exact False.elim (((h.patch.tip_edge eb er).mp hit).2 off)

end Raised
end FastLDMI.HI
