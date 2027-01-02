import NR15.Flag.PaleLayout

/-! Membership and monotonicity certificates for the sorted pair list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Tier.Fold NR15.Run
namespace Pale
variable [DecidableEq F] {a : Fold.Slot x} {b₀ : Level.Sound N x}
  {w : Cabinet F × Fold.Lists} {I : Ids}

namespace Layout
variable (h₀ : w.1 = Uncut.thin x) (u : Fold.Listed b₀ a w.2)
  (r l : Fin (result w).1)


def index (w : Cabinet F × Fold.Lists) (r : Fin (result w).1) :=
  (Merge.output (source w)).1.2 r.val

theorem inputAt : index w r < (fringe w.2).1 ∧ eligibleAt w (index w r) = true := by
  unfold index
  rw [Merge.at_sorted (s:=source w) r.isLt]
  exact (enumerate_spec _ _).valid _
    ((Merge.perm (source w).2 (source w).1.1).inside _ r.isLt)

theorem resultAt : (result w).2 r.val = columnAt w (index w r) := tab_in _ _ r.isLt

theorem inject (c₀ : index w r = index w l) : r = l := by
  unfold index at c₀
  rw [Merge.at_sorted (s:=source w) r.isLt,Merge.at_sorted (s:=source w) l.isLt] at c₀
  have e := Merge.perm (source w).2 (source w).1.1
  exact Fin.ext (e.inj (mem_range.mpr r.isLt) (mem_range.mpr l.isLt)
    ((enumerate_spec _ _).inject _ (e.inside _ r.isLt) _ (e.inside _ l.isLt) c₀))

theorem price :
    (source w).2 (Merge.lookup (source w) r.val) =
      (exitAt w.2 ((result w).2 r.val):ℤ) := by
  rw [resultAt,index,Merge.at_sorted (s:=source w) r.isLt]
  exact tab_in _ _ ((Merge.perm (source w).2 (source w).1.1).inside _ r.isLt)

include h₀ u in
theorem arranged : Layout b₀ a (result w) := by
  constructor
  · intro r
    obtain ⟨i,e,v,_⟩ := valid h₀ u _ (inputAt r).1
    exact ⟨i,v.mp (inputAt r).2,(resultAt r).trans e⟩
  · intro i z
    obtain ⟨r,b,e⟩ := DNS.Stack.Lists.exists u.fringe (mem_image_of_mem _ z.1)
    obtain ⟨j,t,v,_⟩ := valid h₀ u _ b
    have j₀ : j = i := Fin.ext (t.symm.trans e)
    obtain ⟨l,c,d⟩ := (enumerate_spec _ _).all r b (v.mpr (j₀.symm ▸ z))
    let a₀ : Fin (result w).1 := ⟨_,(Merge.inv (s:=source w) c).1⟩
    refine ⟨a₀,(resultAt a₀).trans ?_⟩
    exact (congrArg (columnAt w) ((Merge.align (s:=source w) c).trans d)).trans e
  · intro r l y
    rw [resultAt,resultAt] at y
    exact inject r l (DNS.Stack.Lists.inj u.fringe (mem_range.mpr (inputAt r).1)
      (mem_range.mpr (inputAt l).1) y)
  intro r l h i j e t
  have y (r : Fin (result w).1) (i : Fin N) (e : (result w).2 r.val = i.val) :
      (source w).2 (Merge.lookup (source w) r.val) = (gate b₀ a i:ℤ) := by
    obtain ⟨j,t,_,v⟩ := valid h₀ u _ (inputAt r).1
    have b : j = i := Fin.ext (((resultAt r).trans t).symm.trans e)
    subst j
    rw [price,e,v]
  have g := Merge.up (source w).2 (source w).1.1 r.val l.val (Nat.zero_le _) h l.isLt
  unfold Merge.lookup at y
  rw [y r i e,y l j t] at g
  exact_mod_cast g

end Layout
end Pale
end NR15.Flag.Ordered

