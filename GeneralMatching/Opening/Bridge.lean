import GeneralMatching.Opening.Table

/-! 既存の外側の根は位置を変えない。開いた根の子のうち外側になったものだけを走査する。 -/
namespace GM.Opening
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {s : Paint} {y g : ℕ → ℝ}
  {n i j k z e f a b d v : ℕ} {τ : ℝ} {h h' : Cards} {l : Patch}
  {E : Context} {X : State} {M : World} {p : Ports}

def exposed (o : Unfold F y z) (t : Paint) := ((F.C z).filter (Outer t)).biUnion o.tree.tips

namespace Repainted
variable (r : Repainted n F s y τ g h h' z i b l) (o : Unfold F y z)
include r o

theorem light_iff (hv : v ∈ F.I) (ne : F.top v ≠ z) :
    seen o.tree (Walk.updated o.tree s n h') v ↔ seen F s v := by
  rw [seen,seen,o.old_top hv ne]
  by_cases hi : F.top v = i
  · rw [hi]; exact iff_of_true (outer_iff.mpr (.inr ⟨_,r.previous o⟩)) r.outer
  rw [Outer,(r.same_root o (Tree.index hv) ne hi).1]; rfl

omit o in
theorem apart (hv : seen F s v) : F.top v ≠ z :=
  fun e => not_outer r.inner (e ▸ (show Outer s (F.top v) from hv))

theorem spread :
    Spread F s o.tree (Walk.updated o.tree s n h') (exposed o (Walk.updated o.tree s n h')) := by
  refine ⟨o.keep.prune_leaves,?_,?_,?_⟩
  · intro v hv
    obtain ⟨a,b⟩ := mem_lit.mp hv
    exact mem_lit.mpr ⟨o.keep.prune_leaves.symm ▸ a,
      (r.light_iff o (F.leaves_sub a) (r.apart b)).mpr b⟩
  · have sub : F.C z ⊆ o.tree.R := fun _ hc => o.inside hc
    ext v
    rw [exposed,tips_mem ((filter_subset ..).trans sub),mem_filter,mem_sdiff,mem_lit,mem_lit]
    have hl : o.tree.leaves = F.leaves := o.keep.prune_leaves
    rw [hl]
    by_cases hv : v ∈ F.leaves
    · by_cases eq : F.top v = z
      · have a := o.new_top (o.keep.tips hv) eq
        have no : ¬seen F s v := fun x => r.apart x eq
        simp only [a,no,hv,true_and,not_false_eq_true,and_true]
        rfl
      · have old := o.old_top (F.leaves_sub hv) eq
        have no : o.tree.top v ∉ F.C z := old.symm ▸
          disjoint_left.mp o.dis (Tree.index (F.leaves_sub hv))
        rw [r.light_iff o (F.leaves_sub hv) eq]
        tauto
    simp [hv]
  · intro v hv w hw eq
    obtain ⟨a,b⟩ := mem_lit.mp hv
    obtain ⟨c,d⟩ := mem_lit.mp hw
    rw [o.old_top (F.leaves_sub a) (r.apart b),o.old_top (F.leaves_sub c) (r.apart d),eq]

theorem shrinks : Shrinks F s o.tree (Walk.updated o.tree s n h') := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro v hv
  obtain ⟨a,b⟩ := mem_hidden.mp hv
  have hi := o.keep.small a
  exact mem_hidden.mpr ⟨hi,fun x => b ((r.light_iff o hi (r.apart x)).mpr x)⟩

theorem bridge :
    Bridge F s y g o.tree (Walk.updated o.tree s n h') y (intercept n h') τ
      (exposed o (Walk.updated o.tree s n h')) := by
  refine ⟨r.spread o,o.height,?_⟩
  intro v hv _
  have leaf : v ∈ F.leaves := o.keep.prune_leaves ▸ hv
  rw [shift,shift]
  by_cases eq : F.top v = z
  · have k := o.new_top (o.keep.tips leaf) eq
    obtain ⟨_,p⟩ := r.inherited k
    rw [eq]; exact shifted_eq p (o.inside k)
  have hi := F.leaves_sub leaf
  rw [o.old_top hi eq]
  by_cases ne : F.top v = i
  · rw [ne]; exact shifted_eq r.moved (o.old r.old r.ne)
  obtain ⟨col,w⟩ := r.same_root o (Tree.index hi) eq ne
  rw [w,←speed_eq,col,speed_eq]

theorem keeps (nz : j ≠ z) (ni : j ≠ i) (hc : j ∉ F.C z) :
    Unchanged F s y g o.tree (Walk.updated o.tree s n h') y (intercept n h') j := by
  refine ⟨by rw [o.roots]; simp [nz,hc],fun hj => ?_⟩
  obtain ⟨col,w⟩ := r.same_root o hj nz ni
  exact ⟨o.keep.prune_tips j,col,rfl,w⟩

end Repainted

end
end GM.Opening

