import LDMI.Remap

/-! Nonsingularity of the initial segments required in the first pass.
Peel unused tips using the non-vanishing original bud entries. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c : V → V} {u : Wide V K W} {x i j k h b : V} {P J L X Y : Finset V}
  {l : V → ℕ}
set_option linter.unusedSectionVars false

namespace Full
variable (a : Full I r P c l u)
include a
local notation "U" => I.f.wide c P (r.d.pos ∩ P)
local notation "C" => I.f.turn c (r.d.pos ∩ P)

theorem unused_reg (sub : J ⊆ r.d.cuts \ P) (sx : X ⊆ U)
    (rx : Reg u.A X) : Reg u.A (I.f.aux J ∪ X) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    have sj := sub.trans sdiff_subset
    by_cases ne : J.Nonempty
    · obtain ⟨b,hb,one⟩ := a.old.lam.aux_first sj ne
      obtain ⟨hk,np⟩ := mem_sdiff.mp (sub hb)
      have bl := a.old.bud_live hk
      have tl := a.old.tip_live hk
      have eb : Edge u.A (I.f.mate b) b := by
        rw [Edge,a.fixed _ tl _ bl]
        exact a.old.alt.flip (a.old.norm.edge b hk)
      have leg := (I.f.aux_mono sj).trans a.old.aux_live
      have only : ∀ j ∈ I.f.aux J ∪ X, Edge u.A (I.f.mate b) j → j = b := by
        intro j hj he
        rcases mem_union.mp hj with g|g
        · by_contra hne
          apply he
          rw [a.fixed _ tl _ (leg g)]
          apply a.old.norm.tip _ hk j (leg g) _ hne
          exact fun h => a.alt.ne he (one j g h).symm
        exact False.elim (he (a.zero _ hk np _ (sx g)))
      rw [reg_leaf a.alt (mem_union_left _ (I.f.aux_tip hb))
        (mem_union_left _ (I.f.aux_bud hb)) eb only]
      have nb : b ∉ X := fun h => np
        ((a.mir.wide_old (a.old.space bl) a.bank).mp (sx h))
      have nt : I.f.mate b ∉ X := fun h => np ((a.bud_iff hk).mpr
        ((a.mir.wide_old (a.old.space tl) a.bank).mp (sx h)))
      rw [show (I.f.aux J ∪ X) \ {I.f.mate b,b} = I.f.aux (J.erase b) ∪ X by
        rw [← sdiff_singleton_eq_erase,a.old.lam.ok.aux_sdiff (sj.trans a.old.lam.bank)
          (singleton_subset_iff.mpr (a.old.lam.bank hk)),Frame.aux_singleton]
        grind]
      exact ih _ (erase_ssubset hb) ((erase_subset ..).trans sub)
    · simpa [not_nonempty_iff_eq_empty.mp ne] using rx

theorem prefix_reg (n : ℕ) : Reg u.A (U ∆ (I.f.aux (r.d.pos.filter fun i => l i < n)).image C) := by
  rw [a.xor_prefix n]
  exact a.unused_reg (sdiff_subset_sdiff ((filter_subset ..).trans r.d.pos_sub) (Subset.refl _))
    (I.f.wide_mono c (Subset.refl _) (inter_subset_inter (r.d.tail_sub ..) (Subset.refl P)))
    (a.suffix n)

end Full
end LDMI
