import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint

/-! Matchings are partner maps. Only values on the indicated set matter.
This avoids quotienting edge lists by order or by reversal. -/

open Finset
open scoped symmDiff

attribute [grind =] Finset.mem_symmDiff Finset.disjoint_left

namespace LDMI

variable {V : Type*} {s t u : Finset V} {x y : V} {m n : V → V}

structure Paired (m : V → V) (s : Finset V) : Prop where
  mem : ∀ ⦃i⦄, i ∈ s → m i ∈ s
  inv : ∀ ⦃i⦄, i ∈ s → m (m i) = i
  ne : ∀ ⦃i⦄, i ∈ s → m i ≠ i

@[simp] theorem Paired.empty (m : V → V) : Paired m ∅ := by
  constructor <;> simp

theorem Paired.congr (h : Paired m s) (e : ∀ i ∈ s, n i = m i) : Paired n s where
  mem i hi := e i hi ▸ h.mem hi
  inv i hi := by rw [e i hi, e _ (h.mem hi), h.inv hi]
  ne i hi := by rw [e i hi]; exact h.ne hi

theorem Paired.restrict (h : Paired m s) (sub : t ⊆ s)
    (cl : ∀ i ∈ t, m i ∈ t) : Paired m t :=
  ⟨fun i => cl i, fun _ hi => h.inv (sub hi), fun _ hi => h.ne (sub hi)⟩

section
variable [DecidableEq V]

theorem Paired.union (h : Paired m s) (g : Paired m t) : Paired m (s ∪ t) := by
  constructor <;> intro i hi <;> rcases mem_union.mp hi with hi | hi
  · exact mem_union_left _ (h.mem hi)
  · exact mem_union_right _ (g.mem hi)
  · exact h.inv hi
  · exact g.inv hi
  · exact h.ne hi
  · exact g.ne hi

theorem Paired.inter (h : Paired m s) (g : Paired m t) : Paired m (s ∩ t) :=
  h.restrict inter_subset_left fun _ hi =>
    mem_inter.mpr ⟨h.mem (mem_inter.mp hi).1, g.mem (mem_inter.mp hi).2⟩

theorem Paired.sdiff (h : Paired m s) (g : Paired m t) : Paired m (s \ t) :=
  h.restrict sdiff_subset fun _ hi => by
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨h.mem hi, fun ht => hi' (h.inv hi ▸ g.mem ht)⟩

theorem Paired.symmDiff (h : Paired m s) (g : Paired m t) : Paired m (s ∆ t) :=
  (h.sdiff g).union (g.sdiff h)

theorem paired_two (hne : x ≠ y) (hm : m x = y) (hn : m y = x) :
    Paired m {x,y} := by constructor <;> grind

theorem Paired.pair (h : Paired m s) (hx : x ∈ s) : Paired m {x,m x} :=
  paired_two (h.ne hx).symm rfl (h.inv hx)

theorem Paired.remove (h : Paired m s) (hx : x ∈ s) :
    Paired m (s \ {x,m x}) := h.sdiff (h.pair hx)

theorem Paired.induction {p : Finset V → Prop} (h : Paired m s)
    (empty : p ∅)
    (step : ∀ x t, x ∉ t → m x ∉ t → m x ≠ x → m (m x) = x →
        Paired m t → p t → p (insert x (insert (m x) t))) : p s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : s.Nonempty
    · obtain ⟨x,hx⟩ := e
      have hm := h.mem hx
      have hs : ({x,m x} : Finset V) ⊆ s := by grind
      have ht := h.remove hx
      have hr := ih _ (sdiff_ssubset hs (by simp)) ht
      have eq : s = insert x (insert (m x) (s \ {x,m x})) := by ext; grind
      exact eq.symm ▸ step x _ (by simp) (by simp) (h.ne hx) (h.inv hx) ht hr
    · exact (not_nonempty_iff_eq_empty.mp e).symm ▸ empty

theorem Paired.even (h : Paired m s) : s.card % 2 = 0 := by
  refine h.induction (p := fun t => t.card % 2 = 0) (by simp) ?_
  intro x t hx hy hn _ _ ih
  rw [card_insert_of_notMem (by simp [hx, hn.symm]), card_insert_of_notMem hy]
  omega

/-- Join disjoint partial matchings, with the left part first. -/
def join (s : Finset V) (m n : V → V) (i : V) := if i ∈ s then m i else n i

def link (x y : V) (m : V → V) (i : V) :=
  if i = x then y else if i = y then x else m i

@[simp] theorem link_l : link x y m x = y := by simp [link]
@[simp] theorem link_r : link x y m y = x := by simp [link]
theorem link_off (hx : x ∉ s) (hy : y ∉ s) {i : V} (hi : i ∈ s) :
    link x y m i = m i := by unfold link; grind

theorem Paired.join (h : Paired m s) (g : Paired n t) (d : Disjoint s t) :
    Paired (LDMI.join s m n) (s ∪ t) := by
  have hl : Paired (LDMI.join s m n) s := h.congr fun i hi => by simp [LDMI.join, hi]
  have hr : Paired (LDMI.join s m n) t :=
    g.congr fun i hi => by simp [LDMI.join, disjoint_left.mp d.symm hi]
  exact hl.union hr

theorem Paired.link (h : Paired m s) (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y) :
    Paired (LDMI.link x y m) (insert x (insert y s)) := by
  have hl := paired_two hne (link_l (m := m)) link_r
  have hr := h.congr (n := LDMI.link x y m) fun _ hi => link_off hx hy hi
  simpa using hl.union hr

end

variable {G D : V → V → Prop}

structure Match (G : V → V → Prop) (s : Finset V) (m : V → V) : Prop
    extends Paired m s where
  edge : ∀ ⦃i⦄, i ∈ s → G i (m i)

def Rigid (G : V → V → Prop) (s : Finset V) (m : V → V) : Prop :=
  Match G s m ∧ ∀ n, Match G s n → ∀ i ∈ s, n i = m i

theorem Match.mono (h : Match G s m) (hgd : ∀ i ∈ s, ∀ j ∈ s, G i j → D i j) :
    Match D s m := ⟨h.toPaired, fun _ hi => hgd _ hi _ (h.mem hi) (h.edge hi)⟩

theorem Match.congr (h : Match G s m) (e : ∀ i ∈ s, n i = m i) : Match G s n :=
  ⟨h.toPaired.congr e, fun i hi => by rw [e i hi]; exact h.edge hi⟩

theorem Match.restrict (h : Match G s m) (sub : t ⊆ s) (p : Paired m t) :
    Match G t m := ⟨p, fun _ hi => h.edge (sub hi)⟩

@[simp] theorem Match.empty (G : V → V → Prop) (m : V → V) : Match G ∅ m :=
  ⟨Paired.empty m, by simp⟩

variable [DecidableEq V]

theorem Match.join (h : Match G s m) (g : Match G t n) (d : Disjoint s t) :
    Match G (s ∪ t) (LDMI.join s m n) := by
  refine ⟨h.toPaired.join g.toPaired d, ?_⟩
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · simpa [LDMI.join,hi] using h.edge hi
  · simpa [LDMI.join,disjoint_left.mp d.symm hi] using g.edge hi

theorem Match.link (h : Match G s m) (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y)
    (a : G x y) (b : G y x) :
    Match G (insert x (insert y s)) (LDMI.link x y m) := by
  refine ⟨h.toPaired.link hx hy hne, ?_⟩
  intro i hi
  simp only [mem_insert] at hi
  rcases hi with rfl | rfl | hi
  · simpa using a
  · simpa using b
  · rw [link_off hx hy hi]; exact h.edge hi

theorem Rigid.restrict (h : Rigid G s m) (sub : t ⊆ s) (p : Paired m t) :
    Rigid G t m := by
  refine ⟨h.1.restrict sub p, fun n hn i hi => ?_⟩
  have hu := h.1.restrict sdiff_subset (h.1.toPaired.sdiff p)
  have hg := hn.join hu disjoint_sdiff
  rw [union_sdiff_of_subset sub] at hg
  simpa [join,hi] using h.2 _ hg _ (sub hi)

theorem Rigid.remove (h : Rigid G s m) (hx : x ∈ s) :
    Rigid G (s \ {x,m x}) m := h.restrict sdiff_subset (h.1.toPaired.remove hx)

/-- Internal points are paired, and all the remaining points in a cut
are ports. This is also used for a route with designated open ends. -/
def ports (s : Finset V) (m : V → V) : Finset V := s.filter fun i => m i = i ∨ m i ∉ s

@[simp, grind =] theorem mem_ports :
    x ∈ ports s m ↔ x ∈ s ∧ (m x = x ∨ m x ∉ s) := mem_filter

theorem ports_subset : ports s m ⊆ s := filter_subset _ _

theorem Paired.port_iff (h : Paired m s) (ht : t ⊆ s) :
    x ∈ ports t m ↔ x ∈ t ∧ m x ∉ t := by
  by_cases hx : x ∈ t
  · simp [hx, h.ne (ht hx)]
  · simp [hx]

theorem Paired.inner (h : Paired m s) (ht : t ⊆ s) : Paired m (t \ ports t m) := by
  apply h.restrict (sdiff_subset.trans ht)
  intro i hi
  have e := h.inv (ht (mem_sdiff.mp hi).1)
  have n := h.ne (ht (mem_sdiff.mp hi).1)
  grind

theorem Paired.cut_parity (h : Paired m s) (ht : t ⊆ s) :
    (ports t m).card % 2 = t.card % 2 := by
  have he := (h.inner ht).even
  rw [card_sdiff_of_subset ports_subset] at he
  have hc : (ports t m).card ≤ t.card := card_le_card ports_subset
  omega

end LDMI
