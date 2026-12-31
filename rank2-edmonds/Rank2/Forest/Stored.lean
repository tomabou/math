import Rank2.Forest.Ancestry
import Rank2.Forest.RankPanel

/-! Why one representative terminal row per marked original tree
suffices. The line argument is restricted to an original component,
which need not have been a candidate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Space Charge
open scoped Classical

variable {m p : ℕ} {K I J : Type} [Field K] {O Y Z : Memory m p}
    {C : Mid m K} {R R₀ W : EntryTable m p K} {u : Probe p K}
    {H : Tracks O Y} {S : Finset Y.nodes}
    {T : Journal Y} {P : Draft T}

structure Memory.Original (O : Memory m p) (C : Mid m K)
    (R : EntryTable m p K) (u : Probe p K) : Prop where
  good : O.Prepared C R u
  pivot : O.Canonical (R*u)
  previous : ∀ i, (O.stamp i).locked = false → OnLine (O.forest.set i) (R*u) (actual R)

theorem Memory.Original.input (ho : O.Original C R u) (i : O.nodes) :
    O.forest.set i (O.forest.inPivot i).1 = true ∧ (R*u) (O.forest.inPivot i) () ≠ 0 := by
  rw [(ho.pivot i).2]
  exact ⟨(O.forest.tree i).mem,
    pivot_ne (ho.good.kept.live _ (O.cover.inside i _ (O.forest.tree i).mem))⟩

variable [Fintype I] [Fintype J] {M : Matrix I (Fin p) K} {N : Matrix J (Fin p) K}
    {E : Finset O.nodes}

structure Terminals (O : Memory m p) (E : Finset O.nodes) (R₀ R : EntryTable m p K)
    (M : Matrix I (Fin p) K) : Prop where
  change : Spans M (R-R₀)
  saved : ∀ i ∈ E, Spans M (atRow R₀ (O.forest.inPivot i))

theorem Terminals.init (O : Memory m p) (R : EntryTable m p K) (M : Matrix I (Fin p) K) :
    Terminals O ∅ R R M :=
  ⟨by rw [sub_self]; exact .zero _,by simp⟩

theorem Terminals.extend (h : Terminals O H.banked R₀ R M) (he : Spans N M)
    (hd : Spans N (W-R))
    (hr : ∀ i ∈ H.extra S P, Spans N (atRow R₀ (O.forest.inPivot i))) :
    Terminals O (H.paid S P) R₀ W N := by
  refine ⟨?_,?_⟩
  · simpa only [sub_add_sub_cancel] using hd.add (he.trans h.change)
  · intro i hi
    rcases Finset.mem_union.mp hi with hh|hh
    · exact he.trans (h.saved i hh)
    · exact hr i hh

theorem Memory.Original.rows (ho : O.Original C R₀ u) {i : O.nodes}
    (hi : (O.stamp i).locked = false) (hs : Spans M (atRow R₀ (O.forest.inPivot i))) :
    Spans M (take (O.forest.set i) R₀) := by
  obtain ⟨r,hr⟩ := line_factor.mp (ho.previous i hi)
  let a : Slice (O.forest.set i) := ⟨O.forest.inPivot i,(ho.input i).1⟩
  have hh : Spans M (atRow (take (O.forest.set i) R₀) a) := hs
  rw [hr,prod_row] at hh
  rw [hr]
  exact (hh.unsmul (ho.input i).2).left _

theorem Terminals.full (h : Terminals O (H.paid S P) R₀ R M) (ho : O.Original C R₀ u)
    (hp : P.Loyal) {r : P.Nodes} (ha : P.available r) (hr : ¬H.reuse S P r) :
    Spans M (take (P.shape r) R) := by
  have hs : Spans M (take (P.shape r) R₀) := by
    apply Spans.all_rows
    intro i
    change Spans M (atRow R₀ i.val)
    cases ht : O.forest.active i.val.1
    · have he : atRow R₀ i.val = 0 := by
        ext j k
        exact ho.good.valid.zeroRight _ ht i.val.2 k
      rw [he]
      exact .zero _
    obtain ⟨j,hj⟩ := O.cover.cover _ ht
    have hb : j ∈ H.paid S P := by_contra fun he =>
      hr ⟨j,he,H.affected hj i.property⟩
    have hw := ho.rows (H.allowed hp ha hj i.property) (h.saved j hb)
    exact hw.atRow ⟨i.val,hj⟩
  have hh := (h.change.take (P.shape r))
  change Spans M (take (P.shape r) R - take (P.shape r) R₀) at hh
  simpa only [sub_add_cancel] using hh.add hs

end Rank2.Forest
