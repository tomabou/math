import NR53.ShellAll

/-! Each position contributes to at most one grade. At the upper grades charge the first endpoints of the selected forest, before lifting the paths. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
open NR53.Transfer

section
open UMP.Shell.TreeTransfer.Twins
namespace Scene
variable (s : Scene F)

def layer (j : ℕ) := (positions s.m).filter (fun x => decide (s.a x = j))
def tierSize (k : ℕ) := (s.layer (s.p+k)).length

omit [DecidableEq F] in
theorem rooms (l : ℕ) :
    ∑ i ∈ Finset.range l, s.tierSize (i+1) ≤ s.size := by
  have h : ((List.range l).map (fun i => s.p+(i+1))).Nodup :=
    List.nodup_range.map (by intro i j e;dsimp at e;omega)
  have b := Transfer.total h s.a id (positions s.m)
  simp only [nnz,neighbors,List.map_map,Function.comp_def,List.length_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Shell.size] at b
  exact b

variable {s} {a : s.V → ℕ}

theorem Context.start_bound (c : s.Context a f) :
    (s.gate f).net.forest.length ≤ (s.layer f).length := by
  let g := s.gate f
  have h : (g.net.forest.map Prod.fst).toFinset ⊆ ((s.layer f).map s.port).toFinset := by
    intro v m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    obtain ⟨_,x,y,t,z,_⟩ := g.arc.mp (g.net.valid.1.genuine p.1 p.2 hp)
    have grade := (c.grades t).1
    have off : x ≠ test _ := by
      intro e
      exact c.high.not_ge (grade.symm.trans_le ((congrArg a e).trans_le c.le))
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨allPositions _,decide_eq_true ((c.agree x off).trans grade)⟩,z⟩)
  have r := (Finset.card_le_card h).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup g.net.valid.2,List.length_map] at r
  exact r.trans_eq (List.length_map s.port)

theorem Context.probes_bound (c : s.Context a f) :
    (s.gate f).probes.length ≤ 2*(s.layer f).length := by
  let g := s.gate f
  refine (List.length_filterMap_le _ _).trans ?_
  change g.net.tests.length ≤ _
  rw [Net.tests,List.length_map]
  exact (g.net.run.size _).trans (Nat.mul_le_mul_left _ c.start_bound)

end Scene
end

/-! The number of recovered directions in all grades is linear in the size of the local problem. -/
section

namespace Scene
variable (s : Scene F)

theorem low_length (k : ℕ) : (s.fromLow k).length ≤ s.tierSize k := by
  have b (l : List s.V) :
      (l.filterMap (fun x => (s.front k (addr x)).map (lowRay (F:=F)))).length ≤
        (l.filter (fun x => decide (s.a x = s.p+k))).length := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases u : s.front k (addr x)
      · by_cases e : s.a x = s.p+k <;> simp [u,e] <;> omega
      · have e := (s.reached k).good x _ u
        have z : s.a x = s.p+k := e.1 ▸ e.2.grade
        simp [u,z,ih]
  exact b _

variable {s} {a : s.V → ℕ}

theorem Endpoint.length_bound (c : s.Endpoint a k) :
    (s.rays k).length ≤ 2*s.tierSize k := by
  rw [rays]
  split
  · exact (s.low_length k).trans (Nat.le_mul_of_pos_left _ (by decide))
  next e =>
    rw [fromHigh,List.length_map]
    exact (c.high e).probes_bound

end Scene

theorem Request.count_rays (i : Request F) :
    ∑ j ∈ Finset.range i.limit, (i.s.rays (j+1)).length ≤ 2*i.s.size := by
  refine (Finset.sum_le_sum (s:=Finset.range i.limit)
    (fun j h => (i.valid j (Finset.mem_range.mp h)).length_bound)).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (i.s.rooms i.limit)

end

end NR53.Shell
