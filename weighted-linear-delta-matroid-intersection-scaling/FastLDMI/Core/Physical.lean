import LDMI.Linear
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

/-!
# Coordinates of a complete-selection problem

The left summand contains obligatory terminals. Each optional object
owns one coordinate in each copy of the right summand.
-/
open Finset LDMI Sum
open scoped symmDiff

namespace FastLDMI

abbrev Axes (T I : Type) := T ⊕ (I ⊕ I)

variable {T I K : Type}

def axes (t : Finset T) (d : Finset I) : Finset (Axes T I) :=
  t.disjSum (d.disjSum d)

def Complete [Fintype T] [Fintype I] [Field K]
    (A : Mat (Axes T I) K) (d : Finset I) : Prop :=
  Reg A (axes univ d)

def mate : Axes T I → Axes T I := Sum.map id Sum.swap

@[simp] lemma mem_terminal {t : Finset T} {d : Finset I} {x : T} :
    inl x ∈ axes t d ↔ x ∈ t := by simp [axes]

@[simp] lemma mem_first {t : Finset T} {d : Finset I} {x : I} :
    inr (inl x) ∈ axes t d ↔ x ∈ d := by simp [axes]

@[simp] lemma mem_second {t : Finset T} {d : Finset I} {x : I} :
    inr (inr x) ∈ axes t d ↔ x ∈ d := by simp [axes]

@[simp] lemma axes_empty : axes (∅ : Finset T) (∅ : Finset I) = ∅ := by
  ext i; rcases i with _|(_|_) <;> simp

@[simp] lemma axes_card (t : Finset T) (d : Finset I) :
    (axes t d).card = t.card + (d.card + d.card) := by simp [axes]

lemma axes_subset {t u : Finset T} {d e : Finset I} :
    axes t d ⊆ axes u e ↔ t ⊆ u ∧ d ⊆ e := by
  refine ⟨fun h => ⟨fun _ hi => mem_terminal.mp (h (mem_terminal.mpr hi)),
    fun _ hi => mem_first.mp (h (mem_first.mpr hi))⟩, ?_⟩
  exact fun h => disjSum_mono h.1 (disjSum_mono h.2 h.2)

variable [DecidableEq T] [DecidableEq I]

theorem axes_symmDiff (t u : Finset T) (d e : Finset I) :
    axes (t ∆ u) (d ∆ e) = axes t d ∆ axes u e := by
  ext i; rcases i with _|(_|_) <;> simp [mem_symmDiff]

theorem axes_union (t u : Finset T) (d e : Finset I) :
    axes (t ∪ u) (d ∪ e) = axes t d ∪ axes u e := by
  ext i; rcases i with _|(_|_) <;> simp

theorem axes_sdiff (t u : Finset T) (d e : Finset I) :
    axes (t \ u) (d \ e) = axes t d \ axes u e := by
  ext i; rcases i with _|(_|_) <;> simp

omit [DecidableEq T] [DecidableEq I] in
theorem axes_disjoint {t u : Finset T} {d e : Finset I} :
    Disjoint (axes t d) (axes u e) ↔ Disjoint t u ∧ Disjoint d e := by
  simp only [disjoint_left]
  constructor
  · intro h
    exact ⟨fun _ hi hj => h (mem_terminal.mpr hi) (mem_terminal.mpr hj),
      fun _ hi hj => h (mem_first.mpr hi) (mem_first.mpr hj)⟩
  · rintro ⟨ht,hd⟩ (x|x|x) hi hj <;> simp only [mem_terminal,mem_first,mem_second] at hi hj
    · exact ht hi hj
    · exact hd hi hj
    · exact hd hi hj

variable [Fintype T]

def terminals (T I : Type) [Fintype T] : Finset (Axes T I) := axes univ ∅

theorem terminal_card (t : Finset T) (d : Finset I) :
    (axes t d ∩ terminals T I).card = t.card := by
  have e : axes t d ∩ terminals T I = axes t ∅ := by
    ext i; rcases i with _|(_|_) <;> simp [terminals]
  rw [e,axes_card]; simp

theorem paired_axes (t : Finset T) (d : Finset I) :
    Paired mate (axes t d \ terminals T I) := by
  constructor <;> rintro (_|(_|_)) <;> simp [mate,terminals]

theorem axes_of_paired {s : Finset (Axes T I)}
    (h : Paired mate (s \ terminals T I)) : ∃ t d, s = axes t d := by
  refine ⟨s.toLeft,s.toRight.toLeft,?_⟩
  ext i
  rcases i with x|(x|x)
  · simp
  · simp
  · simp only [mem_second,mem_toLeft,mem_toRight]
    constructor
    · intro hi
      simpa [mate,terminals] using h.mem (i := inr (inr x)) (by simp [hi,terminals])
    · intro hi
      simpa [mate,terminals] using h.mem (i := inr (inl x)) (by simp [hi,terminals])

end FastLDMI
