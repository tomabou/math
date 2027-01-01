import FastLDMI.HI.Joint

/-!
# Transport of old labels in a single search operation

For an old labelled endpoint, the only new neighbors can be high
labels or unlabelled endpoints. The inserted tip only meets previously
unlabelled endpoints. The earlier-neighbor property of every interior
separator therefore survives without inspecting any stored route.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g x y u v : V T I R} {P Q H : Finset (V T I R)}

structure Advance (B C : Board T I R K) (d : ℕ) : Prop where
  old : Forest B d
  alt : Alt C.matrix
  ranks : Function.Injective C.rank
  order : ∀ i ∈ C.assigned, ∀ j ∈ C.assigned, C.rank i ≤ C.rank j → C.level i ≤ C.level j
  later : ∀ i ∈ C.assigned, ∀ j ∉ C.assigned, C.rank i < C.rank j
  includeLabels : B.assigned ⊆ C.assigned
  level : ∀ i ∈ B.assigned, C.level i = B.level i
  support : ∀ i ∈ B.assigned, C.mask i = B.mask i
  ranked : ∀ i ∈ B.assigned, ∀ j ∈ B.assigned, C.rank i ≤ C.rank j ↔ B.rank i ≤ B.rank j
  unchanged : ∀ i ∈ B.assigned, ∀ j ∈ B.assigned, B.matrix i j = C.matrix i j
  boundary : ∀ i ∈ B.assigned, ∀ j ∉ B.assigned, Edge C.matrix i j →
    ∃ k ∉ B.assigned, Edge B.matrix i k
  high : ∀ i ∈ B.assigned, ∀ j ∉ B.assigned, Edge C.matrix j i →
    j ∈ C.assigned → d ≤ 2 * C.level j
  fixed : ∀ i ∈ B.assigned, i ∉ B.active → ∀ j, C.matrix i j = B.matrix i j

namespace Advance
variable (h : Advance B C d)
include h

theorem after (mem : a ∈ B.assigned) (lo : 2 * B.level a < d)
    (hi : x ∈ C.assigned → d ≤ 2 * C.level x) : C.rank a < C.rank x := by
  by_cases hx : x ∈ C.assigned
  · by_contra! le
    have l := h.order x hx a (h.includeLabels mem) le
    rw [h.level _ mem] at l
    have := hi hx
    omega
  exact h.later _ (h.includeLabels mem) _ hx

theorem early_neighbor (ha : a ∈ B.assigned) (lo : 2 * B.level a < d)
    (hi : x ∈ B.assigned) (e : Edge C.matrix y x) (le : C.rank y ≤ C.rank a) :
    Edge B.matrix y x ∧ B.rank y ≤ B.rank a := by
  have m : y ∈ B.assigned := by
    by_contra n
    exact (h.after ha lo (h.high _ hi _ n e)).not_ge le
  exact ⟨by rw [Edge,h.unchanged _ m _ hi]; exact e,(h.ranked _ m _ ha).mp le⟩

theorem shift (m : P ⊆ B.assigned) :
    Shift B.matrix B.rank (B.early d) C.matrix C.rank (C.early d) P := by
  refine ⟨fun i hi j hj => h.unchanged i (m hi) j (m hj),?_,
    fun i hi j hj => h.ranked i (m hi) j (m hj),?_,?_⟩
  · intro i hi j hj edge
    by_cases l : j ∈ B.assigned
    · exact ⟨j,hj,by rw [Edge,h.unchanged _ (m hi) _ l]; exact edge⟩
    obtain ⟨k,n,z⟩ := h.boundary _ (m hi) _ l edge
    exact ⟨k,fun bad => n (m bad),z⟩
  · intro i hi _ _ p
    change 2 * C.level i < d
    rw [h.level _ (m hi)]
    exact p
  exact fun _ hi _ _ p _ hj _ => h.early_neighbor (m hi) p (m hj)

theorem closed (w : Closed B.matrix B.used P) : Closed C.matrix B.used P := by
  intro i hi n j hj
  obtain ⟨lab,na⟩ := h.old.tips _ hi
  rw [h.fixed _ lab na,w _ hi n _ hj]

theorem late (he : e ∈ B.heads) (hx : x ∈ B.block e) (ne : x ≠ e) :
    C.rank (B.parent e) < C.rank x := by
  have p := h.old.outer _ he
  exact lt_of_not_ge (mt (h.ranked x (p.contents _ hx ne) _ (h.old.live p.parent)).mp
    (p.above _ hx ne).not_ge)

theorem strict (he : e ∈ B.heads) (hx : x ∈ B.block e) (ne : x ≠ e)
    (edge : Edge C.matrix y x) : C.rank (B.parent e) < C.rank y := by
  have p := h.old.outer _ he
  by_contra! le
  obtain ⟨m,l⟩ := h.early_neighbor (h.old.live p.parent) p.early (p.contents _ hx ne) edge le
  exact ne (p.link.exactHit x hx y m l).2

theorem gate (he : e ∈ B.heads) (stable : ∀ j ∈ B.assigned, C.matrix j e = B.matrix j e)
    (new : ∀ j ∉ B.assigned, Edge C.matrix j e → j ∈ C.assigned → d ≤ 2 * C.level j) :
    Gate C.matrix C.rank (B.parent e) e (B.block e) := by
  have p := h.old.outer _ he
  have lab := h.old.live p.parent
  have only : ∀ i ∈ B.block e, ∀ j, Edge C.matrix j i → C.rank j ≤ C.rank (B.parent e) →
      j = B.parent e ∧ i = e := by
    intro i hi j ed le
    by_cases ne : i = e
    · subst i
      have here : j ∈ B.assigned := by
        by_contra n
        exact (h.after lab p.early (new _ n ed)).not_ge le
      rw [Edge,stable _ here] at ed
      exact p.link.exactHit _ hi _ ed ((h.ranked _ here _ lab).mp le)
    exact False.elim ((h.strict he hi ne ed).not_ge le)
  refine ⟨p.link.entrance,by rw [Edge,stable _ lab]; exact p.link.edge,?_,only⟩
  intro i hi j edge
  by_contra! lt
  exact lt.ne (congrArg C.rank (only _ hi _ edge lt.le).1)

theorem route (he : e ∈ B.heads) (gate : Gate C.matrix C.rank b e (B.block e))
    (advance : ∀ i ∈ B.block e, i ≠ e → C.rank b < C.rank i)
    (lv : C.level b = B.level (B.parent e)) (bits : C.mask b = B.mask (B.parent e))
    (hi : u ∈ B.block e) (act : u ∈ B.active) :
    ∃ S ⊆ B.block e, Trace C.toFrame d B.used b e u S := by
  have o := h.old.outer _ he
  obtain ⟨S,s,r⟩ := o.routes u hi act
  have labels : S.erase e ⊆ B.assigned := fun i l =>
    o.contents _ (s (mem_of_mem_erase l)) (mem_erase.mp l).1
  have g : Gate C.matrix C.rank b e S :=
    ⟨r.road.gate.entrance,gate.edge,fun i l => gate.limit i (s l),
      fun i l => gate.exactHit i (s l)⟩
  have changed := (h.shift labels).road Subset.rfl g
    (by change 2 * C.level b < d; rw [lv]; exact o.early)
    (fun _ l _ => advance _ (s (mem_of_mem_erase l)) (mem_erase.mp l).1) r.road
  exact ⟨S,s,r.update changed (h.closed r.closed) bits lv
    (h.support _ (h.old.live act)) (h.level _ (h.old.live act))⟩

end Advance
end FastLDMI.HI
