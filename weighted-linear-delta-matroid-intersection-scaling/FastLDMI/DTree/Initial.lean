import FastLDMI.DTree.Column

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Provisional choices and the duplicated matrix

Every choice gives two equivalent tests. The first has one column
per child and permits arbitrary linear responses. The second is the
ordinary pair-selection problem solved by the shortest search.
-/

def atoms (K : Type) [Field K] (b : Heads g) : Signals g K :=
  fun i => Star.unitVec K (b i)

def active (a b : Heads g) : Finset I := univ.filter fun i => b i ≠ a i

def exposed (a b : Heads g) := paste g fun i => pattern (b i) (a i)

def copies (m : V → V) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K) :
    Mat (Axes T V) K := fun i j => border E F B (Port.pack m i) (Port.pack m j)

omit [DecidableEq T] [Fintype T] [DecidableEq V] [Fintype V] in
theorem copies_alt (m : V → V) (e : Alt E) (b : Alt B) (F : Matrix T V K) :
    Alt (copies m E F B) :=
  ⟨fun _ => (border_alt e b F).diag _,fun _ _ => (border_alt e b F).skew _ _⟩

omit [Fintype V] [Fintype T] [DecidableEq T] in
theorem probes (m : V → V) (d : r h = 0) (f : V → K) (B : Matrix V V K) :
    copies m (bar (r h)) (look h f r) B = Star.duplicate m B f r := by
  have k : away h r = r := by
    ext i; by_cases e : i = h <;> simp [away,e,d]
  funext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [copies,border,Port.pack,Star.duplicate,bar,look,k,d]

omit [Fintype V] [DecidableEq I] in
@[simp] theorem mem_active {i : I} {b : Heads g} : i ∈ active a b ↔ b i ≠ a i :=
  mem_filter.trans (and_iff_right (mem_univ i))

omit [Fintype I] in
@[simp] theorem cut_exposed (a b : Heads g) (i : I) :
    cut g i (exposed a b) = pattern (b i) (a i) := cut_paste g _ i

theorem size_exposed (a b : Heads g) : (exposed a b).card = 2 * (active a b).card := by
  rw [card_sum g,active,card_filter]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cut_exposed]
  by_cases e : b i = a i
  · simp [pattern,e]
  have u : pattern (b i) (a i) = {b i,a i} := by
    ext j
    simp only [pattern,mem_symmDiff,mem_singleton,mem_insert]
    grind
  simp [u,e]

theorem atoms_unit (a b : Heads g) :
    IsUnit (table a (atoms K b) E F B).det ↔
      Reg (border E F B) (univ.disjSum (exposed a b)) := by
  let P : Family g K := fun i => graph (cut g i (exposed a b)) 0
  have s : Lines a (atoms K b) P :=
    ⟨fun _ => coord_plane _,fun i => by
      rw [show P i = graph (pattern (b i) (a i)) 0 from by simp [P]]
      exact Ray.unit ..⟩
  rw [s.clear,← Clear.coordinate]
  simp only [Clear,P,(coordinate g (exposed a b)).on_iff]

theorem choose_header (a b : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) :
    ∃ d : Finset V, d.card = (active a b).card ∧
      (Complete (copies (Port.hub a) E F B) d ↔ IsUnit (table a (atoms K b) E F B).det) := by
  have p : Port.Picks a (exposed a b) := fun i => ⟨b i,cut_exposed ..⟩
  obtain ⟨d,w,e⟩ := p.spread
  refine ⟨d,?_,?_⟩
  · have q := size_exposed a b
    rw [← e,Port.spread,card_image_of_injOn w,card_disjSum] at q
    omega
  unfold Complete copies
  rw [Port.packed,e,atoms_unit,and_iff_right w]

theorem found_header {d : Finset V} (k : Complete (copies (Port.hub a) E F B) d) :
    ∃ b : Heads g, d.card = (active a b).card ∧ IsUnit (table a (atoms K b) E F B).det ∧
      exposed a b = Port.spread (Port.hub a) d := by
  unfold Complete copies at k
  rw [Port.packed] at k
  choose b p using k.1.picks
  have w : exposed a b = Port.spread (Port.hub a) d := by
    ext j
    let x : Part g (g j) := ⟨j,rfl⟩
    rw [← mem_cut g (x:=x),cut_exposed,← p,mem_cut]
  refine ⟨b,?_,(atoms_unit ..).mpr (w.symm ▸ k.2),w⟩
  have q := size_exposed a b
  rw [w,Port.spread,card_image_of_injOn k.1,card_disjSum] at q
  omega

end
end FastLDMI.DTree
