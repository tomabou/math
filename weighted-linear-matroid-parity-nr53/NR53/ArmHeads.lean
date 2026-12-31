import NR53.ArmJoint
import UMP.HITwoGrowAxis

/-! A pivot at a single meeting vertex has two distinct pending
entrances on the bud side. Both are the first names of the compact
lists, even if the full paths were never materialized. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

theorem head_info (ok : c.ChartSource s) (a : ToJoint s u x p) (first : p.head? = some z) :
    (entrances s p).head? = some z ∧ Pending s z ∧ s.parent z = u ∧ c.base z ≠ c.base u := by
  have mem := List.mem_of_mem_head? (show z ∈ p.head? from first)
  have known := entered ok.2.2.2 (arm_chain ok.2.2.1 a) mem (a.away _ mem)
  have link : Link s u z := by
    cases p with
    | nil => simp at first
    | cons i p =>
      cases first
      exact (List.isChain_cons_cons.mp (arm_chain ok.2.2.1 a)).1
  obtain ⟨fixed,par⟩ := link.resolve_left (a.away _ mem)
  rw [fixed] at known
  have un := ok.2.2.2.name _ known fixed
  have side := ok.1.1.bi.flip (ok.1.1.entry.edge z ⟨known,un⟩)
  rw [par] at side
  refine ⟨?_,⟨known,un⟩,par,side⟩
  cases p with
  | nil => simp at first
  | cons i p => cases first; simp [entrances,un]

omit [Field F] [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem first_mem (h : (entrances s p).head? = some x) : x ∈ entrances s p :=
  List.mem_of_mem_head? h

theorem both_heads (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z) :
    ∃ v, f.low.head? = some v ∧
      (entrances s f.high).head? = some z ∧ (entrances s f.low).head? = some v ∧
      z ≠ v ∧ c.base v = c.base z ∧ c.base z = !c.base f.left := by
  have ok := scan.step.ready.good
  have core := bank.beforeChart.core s ok
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  obtain ⟨a,b,nd⟩ := fork_ends ok.2.2.1 lx ly found
  have r := (scan.found bank found).1
  have ym : y ∈ f.low := by
    obtain ⟨_,_,_,_,_,_,_,_,high,_,edge,_⟩ := scan
    exact m.low core r high edge
  obtain ⟨v,ev⟩ : ∃ v, f.low.head? = some v := by
    cases q : f.low with
    | nil => simp [q] at ym
    | cons v w => exact ⟨v,rfl⟩
  obtain ⟨ep,_,_,gp⟩ := head_info ok a m.first
  obtain ⟨eq,_,_,vp⟩ := head_info ok b ev
  rw [← m.same] at vp
  have ne : z ≠ v := (List.nodup_append.mp nd).2.2 z
    (in_entrances.mp (first_mem ep)).1 v (in_entrances.mp (first_mem eq)).1
  refine ⟨v,ev,ep,eq,ne,?_⟩
  cases h : c.base f.left <;> cases i : c.base z <;> cases j : c.base v <;>
    simp_all only [not_true_eq_false,Bool.not_true,Bool.not_false,ne_eq,not_false_eq_true,
      Bool.false_eq_true, Bool.true_eq_false,and_self]

end NR53.Ordinary.HI
