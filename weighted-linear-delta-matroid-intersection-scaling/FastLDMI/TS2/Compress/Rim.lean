import FastLDMI.TS2.Compress.Test

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

def Rim (s : Slots V) (h : V) : Finset V :=
  univ.filter fun i => s.hub i ≠ h ∨ i = h

def Core (s : Slots V) (h : V) (R : Finset V) := Rim s h ∪ R

def Wing (s : Slots V) (h : V) (J : Finset V) :=
  Distinct s.hub J ∧ ∀ i ∈ J, s.hub i ≠ h

def room (s : Slots V) (h : V) (J : Finset V) := insert h (spread s.hub J)

theorem mem_rim : i ∈ Rim s h ↔ s.hub i ≠ h ∨ i = h := by simp [Rim]

theorem off_rim : i ∉ Rim s h ↔ s.hub i = h ∧ i ≠ h := by simp [mem_rim]

theorem off_core : i ∉ Core s h R ↔ i ∉ Rim s h ∧ i ∉ R := by
  simp [Core]

theorem Wing.subset (u : Wing s h J) : J ⊆ Rim s h := by
  intro i m
  exact mem_rim.mpr (Or.inl (u.2 i m))

theorem Wing.room (u : Wing s h J) (c : s.Valid) :
    Compress.room s h J ⊆ Rim s h := by
  intro i m
  apply mem_rim.mpr
  rcases mem_insert.mp m with l|l
  · exact Or.inr l
  left
  rcases spread_mem.mp l with ⟨j,mj,rfl⟩|mi
  · rw [c.fixed]
    exact u.2 _ mj
  · exact u.2 _ mi

theorem Wing.attach (u : Wing s h J) (c : s.Valid) (p0 : p ∉ Rim s h) :
    Distinct s.hub (insert p J) := by
  obtain ⟨v,l⟩ := distinct_iff.mp u.1
  obtain ⟨a,b⟩ := off_rim.mp p0
  have e (i : V) : s.hub i ≠ p := by
    intro m
    apply b
    rw [←a,←m,c.fixed]
  apply distinct_iff.mpr
  constructor
  · intro i m j n k
    rcases mem_insert.mp m with rfl|mi <;> rcases mem_insert.mp n with rfl|nj
    · rfl
    · exact (u.2 _ nj (k.symm.trans a)).elim
    · exact (u.2 _ mi (k.trans a)).elim
    · exact v mi nj k
  intro i m
  rw [mem_insert,not_or]
  refine ⟨e _,?_⟩
  rcases mem_insert.mp m with rfl|m
  · exact fun d => u.2 _ d ((c.fixed _).trans a)
  exact l i m

theorem Wing.split (u : Wing s h J) (c : s.Valid) (p0 : p ∉ Rim s h) :
    s.Success B f (insert p J) y ↔ KernelTest B (insert p (Compress.room s h J)) f y := by
  have a := (off_rim.mp p0).1
  have e : spread s.hub (insert p J) = insert p (Compress.room s h J) := by
    ext i
    simp only [Compress.room,mem_insert,spread_mem,exists_mem_insert,a]
    grind
  rw [pairProbe,and_iff_right (u.attach c p0),e]

theorem core_spread (c : s.Valid) (u : d ⊆ Core s h R) :
    spread s.hub d ⊆ Core s h R := by
  intro i m
  rcases spread_mem.mp m with ⟨j,_,rfl⟩|m
  · exact mem_union_left _ (mem_rim.mpr (by rw [c.fixed]; exact ne_or_eq ..))
  exact u m

end Compress

end
end FastLDMI.TS2
