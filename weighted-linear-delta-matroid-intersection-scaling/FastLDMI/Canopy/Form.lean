import FastLDMI.Canopy.Tree

/-! # The shape certificate for an exported diagram -/
open Finset LDMI Sum
namespace FastLDMI.Harvest.Diagram
open Numeric Numeric.Entry
variable {W : Type} [DecidableEq W] {k : ℕ} {z : Diagram W k} (h : z.Right)
include h

theorem Right.root : Form z.tree z.d.even := by
  refine ⟨z.d.even_out,rfl,?_,?_,?_,?_⟩
  · intro e a
    rcases z.d.classify a with rfl|⟨i,rfl⟩
    · rw [root_src]
      exact z.d.center_in false
    rw [point_src]
    exact h.valid _
  · intro e a
    exact if_pos a
  · intro e a f b
    rcases z.d.classify a with rfl|⟨i,rfl⟩ <;> rcases z.d.classify b with rfl|⟨j,rfl⟩
    · simp [color,z.d.last]
    · simp [h.same,Ne.symm (z.d.ne_odd _)]
    · simp [lower,z.d.first,z.d.last]
    simp [h.edge]
  intro e a
  rcases z.d.classify a with rfl|⟨i,rfl⟩
  · simp [color,z.d.first,z.d.apart]
  rw [point_bits,point_src,h.out]

theorem Right.layout : Numeric.Entry.Layout z.tree := by
  have l (e : W) (b : e ∉ z.tree.edges) :
      z.tree.src e = z.d.even ∧ z.tree.dst e = z.d.even := by
    refine ⟨?_,if_neg b⟩
    change z.source e = _
    rw [source]
    split
    · next t =>
        rw [← (z.d.lookup ..).mp t] at b
        exact (b (z.d.event_in _)).elim
    rfl
  refine ⟨h.root.shape ?_ (fun _ => rfl),fun _ _ => rfl,fun _ _ => rfl,
    fun e b => (l e b).1.trans (l e b).2.symm⟩
  intro x
  rcases x with e|e
  · change z.tree.src e ∈ _
    by_cases a : e ∈ z.tree.edges
    · exact h.root.source _ a
    rw [(l e a).1]
    exact z.d.center_in false
  change z.tree.dst e ∈ _
  by_cases a : e ∈ z.tree.edges
  · rw [h.root.target _ a]; exact h.root.vertex a
  rw [(l e a).2]
  exact z.d.center_in false

end FastLDMI.Harvest.Diagram
