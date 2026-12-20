import LDMI.Divide

/-! A fixed extension of strict containment to a total order. Ties
between equal-sized cuts are settled by the input enumeration. The
numbering also includes unused slots, so no compaction is required. -/
open Finset
namespace LDMI
variable {V W : Type*} [DecidableEq V] [Fintype V] [Field W] [LinearOrder W]
  [IsStrictOrderedRing W] {f : Frame V} {d D : Dual V W}
  {l : V → ℕ} {w : Sweep V} {i j b h : V} {n k : ℕ}
set_option linter.unusedSectionVars false

namespace Sweep
variable (w) (s : V → ℕ)
def before (i j : V) := s i < s j ∨ s i = s j ∧ w.seq.idxOf i < w.seq.idxOf j

instance (i j : V) : Decidable (w.before s i j) := by unfold before; infer_instance

def number (i : V) := (univ.filter fun j => w.before s j i).card

theorem number_lt (q : w.before s i j) : w.number s i < w.number s j := by
  refine card_lt_card ⟨?_,?_⟩
  · intro k hk
    obtain ⟨u,v⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨u,?_⟩
    unfold before at *
    omega
  · intro m
    have g := (mem_filter.mp (m (mem_filter.mpr ⟨mem_univ i,q⟩))).2
    simp [before] at g

theorem number_inj : Function.Injective (w.number s) := by
  intro i j h
  have q : ¬ w.before s i j := fun e => (w.number_lt s e).ne h
  have p : ¬ w.before s j i := fun e => (w.number_lt s e).ne h.symm
  apply (List.idxOf_inj (w.all i)).mp
  unfold before at *
  omega

theorem number_bound (i : V) : w.number s i < Fintype.card V := by
  rw [← card_univ]
  exact card_lt_card ⟨filter_subset ..,fun m => by
    have e := (mem_filter.mp (m (mem_univ i))).2
    simp [before] at e⟩

def get (l : V → ℕ) (base : V) (n : ℕ) := w.pick (fun i => decide (l i = n)) base

end Sweep

structure Schedule (d : Dual V W) (l : V → ℕ) : Prop where
  inj : Function.Injective l
  bound : ∀ i, l i < Fintype.card V
  lt : ∀ i ∈ d.cuts, ∀ j ∈ d.cuts, i ∈ d.inside j → l i < l j

def Dual.order (d : Dual V W) (w : Sweep V) := w.number fun h => (d.inside h).card
def Dual.pref (d : Dual V W) (l : V → ℕ) (n : ℕ) := d.cuts.filter fun i => l i < n
def Dual.tail (d : Dual V W) (l : V → ℕ) (n : ℕ) := d.pos.filter fun i => n ≤ l i

@[simp] theorem Dual.mem_pref : i ∈ d.pref l n ↔ i ∈ d.cuts ∧ l i < n := mem_filter
@[simp] theorem Dual.mem_tail : i ∈ d.tail l n ↔ i ∈ d.pos ∧ n ≤ l i := mem_filter

theorem Dual.pref_sub (d : Dual V W) (l : V → ℕ) (n : ℕ) : d.pref l n ⊆ d.cuts :=
  filter_subset _ _
theorem Dual.tail_sub (d : Dual V W) (l : V → ℕ) (n : ℕ) : d.tail l n ⊆ d.pos :=
  filter_subset _ _

@[simp] theorem Dual.tail_zero (d : Dual V W) (l : V → ℕ) : d.tail l 0 = d.pos := by
  ext; simp

theorem Lam.schedule (a : Lam f d) (w : Sweep V) : Schedule d (d.order w) where
  inj := w.number_inj _
  bound := w.number_bound _
  lt _ hi _ hj g := w.number_lt _ (Or.inl (a.smaller hj hi g))

namespace Schedule
variable (s : Schedule d l)
include s

theorem covers : univ.image l = range (Fintype.card V) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (s.bound i)
  · rw [card_range,card_image_of_injective _ s.inj,card_univ]

theorem get (w : Sweep V) (base : V) (hn : n < Fintype.card V) : l (w.get l base n) = n := by
  have h : n ∈ univ.image l := by rw [s.covers]; exact mem_range.mpr hn
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact of_decide_eq_true (w.hit (p := fun j => decide (l j = n)) base ⟨i,decide_eq_true hi⟩)

theorem tail_empty : d.tail l (Fintype.card V) = ∅ := by
  ext i; simp [not_le.mpr (s.bound i)]

theorem increasing (e : l b = n) (i : V) : l i < n+1 ↔ i = b ∨ l i < n := by
  have eq := s.inj.eq_iff (a := i) (b := b)
  grind
theorem decreasing (e : l b = n) (i : V) : n ≤ l i ↔ i = b ∨ n+1 ≤ l i := by
  have := s.increasing e i
  have : i = b → l i = n := fun h => h.symm ▸ e
  grind

theorem tail_step (e : l b = n) (hb : b ∈ d.pos) :
    d.tail l n = insert b (d.tail l (n+1)) := by
  ext i
  simp only [Dual.mem_tail,mem_insert,s.decreasing e]
  grind
theorem pref_step (e : l b = n) (hb : b ∈ d.cuts) :
    d.pref l (n+1) = insert b (d.pref l n) := by
  ext i
  simp only [Dual.mem_pref,mem_insert,s.increasing e]
  grind

theorem off (a : Lam f d) (hi : i ∈ d.cuts) (hj : j ∈ d.cuts) (le : l j < l i) :
    i ∉ d.inside j ∧ f.mate i ∉ d.inside j := by
  rw [a.tip_iff hj hi]
  have g : i ∉ d.inside j := fun h => (s.lt _ hi _ hj h).asymm le
  grind
end Schedule
end LDMI
