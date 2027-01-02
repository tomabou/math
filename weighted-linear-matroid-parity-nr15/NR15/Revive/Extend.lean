import NR15.Revive.Append

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}

variable {w : Mem ℕ}
namespace Adds
variable (h : Adds b D c D') (s₀ : Saved b D w)
include h s₀

theorem extends_origin : Origin (cols c) (seed (expand b c w)) := by
  constructor
  · constructor
    · intro i v
      by_cases e : i ∈ cols b
      · rw [h.at_old e];exact h.tr (s₀.init.mem _ e)
      rw [h.at_new v e];exact (origin c).mem _ v
    · intro i v
      by_cases e : i ∈ cols b
      · rw [h.at_old e,h.at_old (s₀.init.mem _ e),s₀.init.fixed _ e]
      rw [h.at_new v e,h.at_new ((origin c).mem _ v)
        (fun u => e ((h.chief_in v).mp u)),(origin c).fixed _ v]
    intro i v
    by_cases e : i ∈ cols b
    · rw [h.at_old e];exact s₀.init.low _ e
    rw [h.at_new v e];exact (origin c).low _ v
  intro i v
  have no : i ∉ cols b := fun e => v (h.tr e)
  rw [seed,expand]
  by_cases m : i < extent c
  · rw [tab_in _ _ m]
    split
    · exact s₀.init.unmarked i no
    exact (origin c).unmarked i v
  simp [tab_out _ _ (le_of_not_gt m)]

theorem extends_classes : Classes (rows c) (cols c) (axis c D') (seed (expand b c w)) := by
  refine ⟨(h.extends_origin s₀).toHeads,?_⟩
  intro i g
  by_cases v : i ∈ cols b
  · obtain ⟨y,e⟩ := s₀.stable.value _ v
    refine ⟨y,fun j t u => ?_⟩
    rw [h.at_old v,h.read v,h.read (s₀.init.mem _ v)]
    by_cases a₀ : j ∈ rows b
    · refine e _ a₀ fun r => u (mem_cell.mpr ⟨h.tr (mem_cell.mp r).1,?_⟩)
      rw [h.at_old v,h.at_old (mem_cell.mp r).1,(mem_cell.mp r).2]
    have z (i) : axis b D i j = 0 := by_contra fun a => a₀ (axis_mem a).1
    rw [z,z,mul_zero]
  refine ⟨1,fun j t _ => ?_⟩
  rw [one_mul,h.at_new g v,(h.live.sites g).2]

theorem extend : Saved c D' (expand b c w) := by
  refine ⟨h.extends_origin s₀,h.extends_classes s₀,?_⟩
  intro i a j z e
  by_cases u : i ∈ cols b
  · have v := (h.eq a z e).mp u
    rw [h.at_old u,h.at_old v]
    exact s₀.copies i u j v ((h.copies _ u _ v).mp e)
  rw [h.at_new a u,h.at_new z (fun y => u ((h.eq a z e).mpr y))]
  exact (chief_eq a z).mpr e

theorem arrivals (β : Bool) :
    units c (expand b c w) β ⊆ units b w β ∪ colored (ink c) (Gate.fresh b c) β := by
  intro i t
  obtain ⟨l,a⟩ := mem_colored.mp t
  obtain ⟨g,v⟩ := (h.extends_origin s₀).leaders_iff.mp l
  by_cases e : i ∈ cols b
  · rw [h.at_old e] at v
    exact mem_union_left _ (mem_colored.mpr ⟨s₀.init.leaders_iff.mpr ⟨e,v⟩,
      fun z => (h.input _ e).symm.trans (a z)⟩)
  rw [h.at_new g e] at v
  exact mem_union_right _ (mem_colored.mpr ⟨mem_sdiff.mpr
    ⟨(origin c).leaders_iff.mpr ⟨g,v⟩,e⟩,a⟩)
end Adds

end NR15.Gate
