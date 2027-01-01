import FastLDMI.Crossing.Pull
import FastLDMI.Canopy.Certificate
import FastLDMI.Core.Refine

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


def Stable (m : V → V) (Z : Finset V) : Prop :=
  ∀ i, i ∈ Z ↔ m i ∈ Z

open Harvest

theorem reg_stable (w : Unroll.Path P U s) (p : Alt P.mat) (h : Stable P.mate Z) :
    Reg (transformed w 0) Z ↔ Reg P.mat Z := by
  apply unchanged _ _ _ ((w.valid 0).unit p)
  intro i j u
  have e := (Ground.small (w.valid 0) w.bottom).part j i
  rcases e.mp ((w.valid 0).block u) with rfl|rfl
  · rfl
  exact (h j).symm

variable {q : Pf.Cuts V}

def tag (q : Pf.Cuts V) (i : V) := q.filter (i ∈ ·)

theorem tag_eq : tag q i = tag q j ↔ Pf.same q i j := by
  constructor
  · intro h c hc
    have u : c ∈ tag q i ↔ c ∈ tag q j := by rw [h]
    simpa [tag,hc] using u
  intro h; ext c; by_cases u : c ∈ q
  · simp [tag,u,h c u]
  simp [tag,u]

def cell (q : Pf.Cuts V) (Z : Finset V) (B : Pf.Cuts V) :=
  Z.filter fun i => tag q i = B

theorem cell_sub (q : Pf.Cuts V) (Z : Finset V) (B : Pf.Cuts V) :
    cell q Z B ⊆ Z := filter_subset _ _

theorem cell_stable (h : Stable P.mate Z) (u : ∀ C ∈ q, Stable P.mate C)
    (B : Pf.Cuts V) : Stable P.mate (cell q Z B) := by
  intro i
  have e : tag q i = tag q (P.mate i) := tag_eq.mpr fun C r => u C r i
  simp only [cell,mem_filter,h i,e]

open scoped Classical

theorem cell_reg {A : Mat V K} (r : Reg (Pf.masked A q) Z)
    (B : Pf.Cuts V) : Reg A (cell q Z B) := by
  refine (reg_block r (cell_sub q Z B) ?_).congr ?_
  · intro i hi bi j hj
    apply if_neg
    intro u
    exact bi (mem_filter.mpr ⟨hi,(tag_eq.mpr u).trans (mem_filter.mp hj).2⟩)
  intro i hi j hj
  have u := tag_eq.mp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact (if_pos u).symm


end
end FastLDMI.Crossing
