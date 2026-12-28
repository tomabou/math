import GMP.Graph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# Canonical pair keys and suppression of invalid and duplicate pairs

The input labels are preserved for lifting. Sorting the two endpoints of each
edge and then the two edges of each pair changes neither the forest predicate
nor the number of selected pairs. A feasible selection meets each key class
at most once. The deterministic representative is the least original label.
-/

namespace GMP.Instance

open Finset

section General

variable {V P Q : Type*} [Fintype V] [DecidableEq V]

/-- A relabelling of positions does not change the forest criterion when
the incidence columns agree and the relevant positions are mapped bijectively. -/
theorem forest_relabel_iff (G : Instance V P) (H : Instance V Q)
    {S : Finset (P × Bool)} {T : Finset (Q × Bool)}
    (f : P × Bool → Q × Bool)
    (eq : Set.EqOn G.incidence (H.incidence ∘ f) S)
    (hi : Set.InjOn f S) (him : f '' (S : Set _) = (T : Set _)) :
    G.Forest S ↔ H.Forest T := by
  rw [G.forest_iff_independent, H.forest_iff_independent, ← him,
    linearIndepOn_congr eq]
  exact ⟨LinearIndepOn.image_of_comp f H.incidence, fun h => h.comp_of_image hi⟩

/-- Restrict the input to a prescribed injection of pair labels. -/
def restrictLabels (G : Instance V P) (f : Q ↪ P) : Instance V Q :=
  ⟨fun x => G.edge (f x.1, x.2)⟩

theorem feasible_restrictLabels (G : Instance V P) (f : Q ↪ P) (J : Finset Q) :
    (G.restrictLabels f).Feasible J ↔ G.Feasible (J.map f) := by
  apply forest_relabel_iff _ _ (fun x => (f x.1, x.2)) (fun _ _ => rfl)
  · rintro ⟨p, a⟩ _ ⟨q, b⟩ _ he
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at he
    exact Prod.ext he.1 he.2
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_positions.mpr (mem_map.mpr ⟨y.1, mem_positions.mp hy, rfl⟩)
    · intro hx
      obtain ⟨q, hq, he⟩ := mem_map.mp (mem_positions.mp hx)
      exact ⟨(q, x.2), mem_positions.mpr hq, Prod.ext he rfl⟩

omit [Fintype V] in
/-- The uncompressed graph on a larger vertex set may have isolated vertices. -/
theorem feasible_embed_vertices {U : Type*} [DecidableEq U] (G : Instance U P)
    (H : Instance V P) (f : U ↪ V) (he : ∀ e, H.edge e = Prod.map f f (G.edge e))
    (J : Finset P) : G.Feasible J ↔ H.Feasible J := by
  have hd (S : Finset (P × Bool)) (u : U) : H.degree S (f u) = G.degree S u := by
    simp only [degree, endsAt, he, Prod.map_fst, Prod.map_snd,
      EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h S hS hn
    obtain ⟨u, hu⟩ := h S hS hn
    exact ⟨f u, (hd S u).trans hu⟩
  · intro h S hS hn
    obtain ⟨v, hv⟩ := h S hS hn
    by_cases hm : v ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hm
      exact ⟨u, (hd S u).symm.trans hv⟩
    · have hne : ∀ u, f u ≠ v := fun u h => hm ⟨u, h⟩
      have hz : H.degree S v = 0 := by
        simp [degree, endsAt, he, hne]
      omega

end General

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

/-- Endpoint sorting for an undirected edge. -/
def orient (e : Fin n × Fin n) : Fin n × Fin n :=
  (min e.1 e.2, max e.1 e.2)

/-- Read the smaller undirected edge first in each pair. -/
def slot (e : Fin m × Bool) : Fin m × Bool :=
  (e.1, if toLex (orient (G.edge (e.1, false))) ≤ toLex (orient (G.edge (e.1, true)))
    then e.2 else !e.2)

@[simp] theorem slot_fst (e : Fin m × Bool) : (G.slot e).1 = e.1 := rfl

theorem slot_involutive : Function.Involutive G.slot := by
  rintro ⟨p, b⟩
  simp only [slot]
  split <;> simp_all

/-- Same label set, with canonical orientations and order inside each pair. -/
def canonical : Instance (Fin n) (Fin m) :=
  ⟨fun e => orient (G.edge (G.slot e))⟩

theorem incidence_canonical (e : Fin m × Bool) :
    G.canonical.incidence e = G.incidence (G.slot e) := by
  funext v
  rcases le_total (G.edge (G.slot e)).1 (G.edge (G.slot e)).2 with h | h
  · simp only [incidence, endsAt, canonical, orient, min_eq_left h, max_eq_right h]
  · simp only [incidence, endsAt, canonical, orient, min_eq_right h, max_eq_left h]
    rw [Nat.add_comm]

theorem feasible_canonical (J : Finset (Fin m)) :
    G.canonical.Feasible J ↔ G.Feasible J := by
  apply forest_relabel_iff _ _ G.slot (fun e _ => G.incidence_canonical e)
    G.slot_involutive.injective.injOn
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_positions.mpr ((mem_positions (e := y)).mp hy)
  · intro hx
    exact ⟨G.slot x, mem_positions.mpr ((mem_positions (e := x)).mp hx), G.slot_involutive x⟩

/-- Four vertex coordinates, with orientations and pair order normalized. -/
def key (p : Fin m) : (Fin n × Fin n) × (Fin n × Fin n) :=
  (G.canonical.edge (p, false), G.canonical.edge (p, true))

theorem key_eq_of_raw_eq {p q : Fin m} (he : ∀ b, G.edge (p,b) = G.edge (q,b)) :
    G.key p = G.key q := by
  simp only [key, canonical, slot, he]

/-- Delete every loop and every pair whose own two edges are parallel. -/
def usable (p : Fin m) : Prop :=
  (G.key p).1.1 ≠ (G.key p).1.2 ∧ (G.key p).2.1 ≠ (G.key p).2.2 ∧
  (G.key p).1 ≠ (G.key p).2

instance (p : Fin m) : Decidable (G.usable p) := by
  unfold usable
  infer_instance

private theorem incidence_eq_of_edge_eq {x y : Fin m × Bool} (h : G.edge x = G.edge y) :
    G.incidence x = G.incidence y := by
  funext v
  simp only [incidence, endsAt, h]

private theorem incidence_loop {x : Fin m × Bool} (h : (G.edge x).1 = (G.edge x).2) :
    G.incidence x = 0 := by
  funext v
  change (↑(G.endsAt x v) : ZMod 2) = 0
  unfold endsAt
  rw [h]
  split <;> decide

theorem usable_of_feasible {J : Finset (Fin m)} (hj : G.Feasible J)
    {p : Fin m} (hp : p ∈ J) : G.usable p := by
  have hl := G.canonical.independent_of_forest ((G.feasible_canonical J).mpr hj)
  have hm (b : Bool) : (p,b) ∈ (positions J : Set (Fin m × Bool)) :=
    mem_positions.mpr hp
  refine ⟨fun h => hl.ne_zero (hm false) (G.canonical.incidence_loop h),
    fun h => hl.ne_zero (hm true) (G.canonical.incidence_loop h), ?_⟩
  intro he
  have h := hl.injOn (hm false) (hm true) (G.canonical.incidence_eq_of_edge_eq he)
  cases h

theorem keys_injective {J : Finset (Fin m)} (hj : G.Feasible J) :
    Set.InjOn G.key J := by
  have hl := G.canonical.independent_of_forest ((G.feasible_canonical J).mpr hj)
  intro p hp q hq he
  have he' : G.canonical.edge (p,false) = G.canonical.edge (q,false) := congrArg Prod.fst he
  exact congrArg Prod.fst (hl.injOn (mem_positions.mpr hp) (mem_positions.mpr hq)
    (G.canonical.incidence_eq_of_edge_eq he'))

/-- The key class is nonempty even for a pair which will later be discarded. -/
def keyClass (p : Fin m) : Finset (Fin m) := univ.filter (fun q => G.key q = G.key p)

@[simp] theorem mem_keyClass {p q : Fin m} :
    q ∈ G.keyClass p ↔ G.key q = G.key p := by
  simp [keyClass]

theorem keyClass_nonempty (p : Fin m) : (G.keyClass p).Nonempty :=
  ⟨p, G.mem_keyClass.mpr rfl⟩

/-- The stable choice of the least input index in a key class. -/
def representative (p : Fin m) : Fin m :=
  (G.keyClass p).min' (G.keyClass_nonempty p)

@[simp] theorem key_representative (p : Fin m) : G.key (G.representative p) = G.key p :=
  G.mem_keyClass.mp (min'_mem _ _)

theorem representative_le (p : Fin m) : G.representative p ≤ p :=
  min'_le _ _ (G.mem_keyClass.mpr rfl)

theorem representative_eq_iff {p q : Fin m} :
    G.representative p = G.representative q ↔ G.key p = G.key q := by
  constructor
  · intro h
    simpa only [G.key_representative] using congrArg G.key h
  · intro h
    apply le_antisymm
    · exact min'_le _ _ (G.mem_keyClass.mpr ((G.key_representative q).trans h.symm))
    · exact min'_le _ _ (G.mem_keyClass.mpr ((G.key_representative p).trans h))

@[simp] theorem representative_idem (p : Fin m) :
    G.representative (G.representative p) = G.representative p :=
  G.representative_eq_iff.mpr (G.key_representative p)

/-- The retained labels, described by their mathematical specification. -/
def retained : Finset (Fin m) := (univ.filter G.usable).image G.representative

theorem representative_mem {p : Fin m} (hp : G.usable p) : G.representative p ∈ G.retained :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp⟩)

theorem mem_retained {p : Fin m} :
    p ∈ G.retained ↔ G.usable p ∧ G.representative p = p := by
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    refine ⟨?_, G.representative_idem _⟩
    simpa only [usable, G.key_representative] using (mem_filter.mp hq).2
  · rintro ⟨hp, he⟩
    exact he ▸ G.representative_mem hp

theorem retained_unique : Set.InjOn G.key G.retained := by
  intro p hp q hq he
  exact (G.mem_retained.mp hp).2.symm.trans
    ((G.representative_eq_iff.mpr he).trans (G.mem_retained.mp hq).2)

theorem representatives_injective {J : Finset (Fin m)} (h : G.Feasible J) :
    Set.InjOn G.representative J :=
  fun _ hp _ hq he => G.keys_injective h hp hq (G.representative_eq_iff.mp he)

theorem representatives_feasible {J : Finset (Fin m)} (h : G.Feasible J) :
    G.Feasible (J.image G.representative) := by
  rw [← G.feasible_canonical]
  have hf := (G.feasible_canonical J).mpr h
  let f : Fin m × Bool → Fin m × Bool := fun x => (G.representative x.1, x.2)
  have he (p : Fin m) (b : Bool) :
      G.canonical.edge (p, b) = G.canonical.edge (G.representative p, b) := by
    cases b
    · exact congrArg Prod.fst (G.key_representative p).symm
    · exact congrArg Prod.snd (G.key_representative p).symm
  apply (forest_relabel_iff G.canonical _ (S := positions J) f
    (fun x _ => G.canonical.incidence_eq_of_edge_eq (he x.1 x.2)) ?_ ?_).mp hf
  · rintro ⟨p, a⟩ hp ⟨q, b⟩ hq heq
    have hpq := G.representatives_injective h (mem_positions.mp hp) (mem_positions.mp hq)
      (congrArg Prod.fst heq)
    have hab : a = b := congrArg Prod.snd heq
    exact Prod.ext hpq hab
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_positions.mpr (mem_image.mpr ⟨y.1, mem_positions.mp hy, rfl⟩)
    · intro hx
      obtain ⟨q, hq, heq⟩ := mem_image.mp (mem_positions.mp hx)
      exact ⟨(q, x.2), mem_positions.mpr hq, Prod.ext heq rfl⟩

/-- Every feasible set can be moved to the retained labels at its original size. -/
theorem representatives_cover {J : Finset (Fin m)} (h : G.Feasible J) :
    ∃ K ⊆ G.retained, G.Feasible K ∧ K.card = J.card := by
  refine ⟨J.image G.representative, ?_, G.representatives_feasible h,
    card_image_of_injOn (G.representatives_injective h)⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  exact G.representative_mem (G.usable_of_feasible h hq)

end GMP.Instance
