import GMP.Normalize

/-!
# Dense numbering, active dimensions and lifting

After removing unusable pairs and retaining one input index per key, only
vertices touched by a retained pair are numbered. The public specification
`Packing` allows any dense numbering. The deterministic implementation
`pack` uses increasing input indices for both numberings.
-/

namespace GMP.Instance

open Finset

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

/-- Both slots of both edges in every retained pair. -/
def active : Finset (Fin n) :=
  (positions G.retained).image (fun e => (G.edge e).1) ∪
  (positions G.retained).image (fun e => (G.edge e).2)

theorem active_left {p : Fin m} (hp : p ∈ G.retained) (b : Bool) :
    (G.edge (p,b)).1 ∈ G.active :=
  mem_union_left _ (mem_image_of_mem _ (mem_positions.mpr hp))

theorem active_right {p : Fin m} (hp : p ∈ G.retained) (b : Bool) :
    (G.edge (p,b)).2 ∈ G.active :=
  mem_union_right _ (mem_image_of_mem _ (mem_positions.mpr hp))

theorem active_le : G.active.card ≤ n := by simpa using card_le_univ G.active

theorem retained_le : G.retained.card ≤ m := by simpa using card_le_univ G.retained

/-- The linear input term may be absorbed in the reduced pair count. -/
theorem active_le_four : G.active.card ≤ 4 * G.retained.card := by
  unfold active
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add card_image_le card_image_le).trans (by rw [card_positions]; omega)

/-- Read a retained edge with both endpoints certified active. -/
def activeEdge (p : ↥G.retained) (b : Bool) : ↥G.active × ↥G.active :=
  (⟨(G.edge (p.val,b)).1, G.active_left p.property b⟩,
   ⟨(G.edge (p.val,b)).2, G.active_right p.property b⟩)

/-- The upper bound counts endpoint tuples at active vertices only. -/
theorem retained_le_fourth : G.retained.card ≤ G.active.card ^ 4 := by
  let code := fun p : ↥G.retained => (G.activeEdge p false, G.activeEdge p true)
  have hinj : Function.Injective code := by
    intro p q he
    apply Subtype.ext
    apply G.retained_unique p.property q.property
    apply G.key_eq_of_raw_eq
    intro b
    have hb : G.activeEdge p b = G.activeEdge q b := by
      cases b
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    exact congrArg (Prod.map Subtype.val Subtype.val) hb
  have h := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_prod, Fintype.card_coe, show G.active.card ^ 4 =
    (G.active.card * G.active.card) * (G.active.card * G.active.card) by
      rw [show 4 = 2+2 by rfl, pow_add, pow_two]] using h

theorem active_pos (h : 0 < G.retained.card) : 0 < G.active.card := by
  by_contra hn
  have hle := G.retained_le_fourth
  rw [Nat.eq_zero_of_not_pos hn, zero_pow (by decide : 4 ≠ 0)] at hle
  omega

/-- An admissible compression of the graph. The label map stores the input
identifier returned for each selected pair of the reduced instance. -/
structure Packing where
  reduced : Instance (Fin G.active.card) (Fin G.retained.card)
  label : Fin G.retained.card ↪ Fin m
  vertex : Fin G.active.card ↪ Fin n
  labels : univ.map label = G.retained
  vertices : univ.map vertex = G.active
  edge : ∀ e, G.edge (label e.1, e.2) = Prod.map vertex vertex (reduced.edge e)

def pack : G.Packing where
  reduced := ⟨fun e =>
    Prod.map (G.active.orderIsoOfFin rfl).symm (G.active.orderIsoOfFin rfl).symm
      (G.activeEdge (G.retained.orderIsoOfFin rfl e.1) e.2)⟩
  label := (G.retained.orderEmbOfFin rfl).toEmbedding
  vertex := (G.active.orderEmbOfFin rfl).toEmbedding
  labels := map_orderEmbOfFin_univ G.retained rfl
  vertices := map_orderEmbOfFin_univ G.active rfl
  edge := by
    intro e
    have hm (x : ↥G.active) :
        (G.active.orderEmbOfFin rfl).toEmbedding ((G.active.orderIsoOfFin rfl).symm x) =
          x.val := congrArg Subtype.val ((G.active.orderIsoOfFin rfl).apply_symm_apply x)
    simp only [Prod.map, hm]
    rfl

namespace Packing

variable {G} (d : G.Packing)

def lift (J : Finset (Fin G.retained.card)) : Finset (Fin m) := J.map d.label

@[simp] theorem card_lift (J : Finset (Fin G.retained.card)) :
    (d.lift J).card = J.card := card_map _

theorem lift_subset (J : Finset (Fin G.retained.card)) : d.lift J ⊆ G.retained :=
  d.labels ▸ map_subset_map.mpr (subset_univ J)

theorem feasible_iff (J : Finset (Fin G.retained.card)) :
    d.reduced.Feasible J ↔ G.Feasible (d.lift J) :=
  (feasible_embed_vertices d.reduced (G.restrictLabels d.label) d.vertex d.edge J).trans
    (G.feasible_restrictLabels d.label J)

theorem cover {J : Finset (Fin m)} (h : G.Feasible J) :
    ∃ K, d.reduced.Feasible K ∧ K.card = J.card := by
  obtain ⟨T, hT, ht, he⟩ := G.representatives_cover h
  have hsub : T ⊆ univ.map d.label := by rw [d.labels]; exact hT
  obtain ⟨K, _, rfl⟩ := subset_map_iff.mp hsub
  exact ⟨K, (d.feasible_iff _).mpr ht, (d.card_lift K).symm.trans he⟩

/-- Optimality and the actual objective are preserved, in both directions. -/
theorem maximum_iff (J : Finset (Fin G.retained.card)) :
    d.reduced.Maximum J ↔ G.Maximum (d.lift J) := by
  constructor
  · intro h
    refine ⟨(d.feasible_iff _).mp h.1, ?_⟩
    intro T hT
    obtain ⟨K, hk, he⟩ := d.cover hT
    rw [d.card_lift, ← he]
    exact h.2 K hk
  · intro h
    refine ⟨(d.feasible_iff _).mpr h.1, ?_⟩
    intro K hK
    simpa only [card_lift] using h.2 (d.lift K) ((d.feasible_iff _).mp hK)

end Packing

/-- The empty reduced instance requires no solver call. -/
theorem empty_maximum (he : G.retained.card = 0) : G.Maximum ∅ := by
  refine ⟨G.feasible_empty, ?_⟩
  intro J hJ
  obtain ⟨T, hT, _, ht⟩ := G.representatives_cover hJ
  have hle := card_le_card hT
  rw [ht, he] at hle
  exact hle

/-- The end-to-end wrapper returns original identifiers, including on inputs
containing loops, repeated endpoints, repeated keys or isolated vertices. -/
def preprocess (solve : ∀ a b : ℕ, Instance (Fin a) (Fin b) → Finset (Fin b)) :
    Finset (Fin m) :=
  if G.retained.card = 0 then ∅ else
    G.pack.lift (solve G.active.card G.retained.card G.pack.reduced)

theorem preprocess_maximum
    (solve : ∀ a b : ℕ, Instance (Fin a) (Fin b) → Finset (Fin b))
    (h : ∀ a b, 0 < a → 0 < b → a ≤ 4 * b → b ≤ a ^ 4 →
      ∀ H : Instance (Fin a) (Fin b), H.Maximum (solve a b H)) :
    G.Maximum (G.preprocess solve) := by
  unfold preprocess
  split
  · next he => exact G.empty_maximum he
  · next hne =>
    have hp := Nat.pos_of_ne_zero hne
    apply (G.pack.maximum_iff _).mp
    exact h _ _ (G.active_pos hp) hp G.active_le_four G.retained_le_fourth _

end GMP.Instance
