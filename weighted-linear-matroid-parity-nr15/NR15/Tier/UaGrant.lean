import NR15.Tier.UaRead
import NR15.Tier.SrEndBill
import NR15.Tier.SrLinks
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Glaze
open NR15.Chamber
open NR53 Front Phys Wedge Wedge.Spin Matrix Finset Classical
open NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Repair NR53.Repair.Actual
variable {F : Type} [Field F] {n a : ℕ} [DecidableEq F]
  {i j : Fin n} {k q : ℕ} {u v : Pile F} {z y : Cabinet F}
  {h : Fin n → Pile F} {p π s : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {d : Plate F n} {L : Set (Fin n)}
set_option maxHeartbeats 850000


theorem quota (g : Dual.Terminal.Quota n a z) :
    Dual.Terminal.Quota n a (smooth z) := by
  refine ⟨le_trans (le_of_eq ?_) g.funds,g.height⟩
  apply sum_congr rfl
  intro i _
  have m : Links (z.2 i.val) (keep (z.2 i.val)) := by
    refine ⟨rfl,fun j v => ?_⟩
    rw [kept _ v];rfl
  let p := z.1.1.1.1.2.1 i.val
  change Pile.tokens (keep (z.2 i.val)) i.val p = Pile.tokens (z.2 i.val) i.val p
  rw [Pile.tokens,Pile.tokens,m.streaks]
  rfl

theorem license (g : Dual.Terminal.Licensed n a z) :
    Dual.Terminal.Licensed n a (smooth z) := by
  refine ⟨start g.start,grants g.ready,quota g.shape,g.rows,?_⟩
  rw [Observed.result,← trace]
  exact g.length

theorem dispatch (n a : ℕ) (labels peers : Mem ℕ) (z : Cabinet F) :
    Dual.Terminal.dispatch n a labels peers (smooth z) =
      Dual.Terminal.dispatch n a labels peers z := by
  simp only [Dual.Terminal.dispatch,Observed.post,Observed.directory,
    Observed.indexAt,Observed.result,← trace]

def Uniform (n a : ℕ) (z : Cabinet F) :=
  (∀ i < n, ∀ j < (z.2 i).2.1, ((z.2 i).2.2 j).2.2.2.1.1 = (n,a)) ∧
    (∀ i, n ≤ i → (z.2 i).1 = 0 ∧ (z.2 i).2.1 = 0)

theorem thin_smooth (h : Uniform n a z) :
    Uncut.thin (smooth z) = ((Uncut.thin z).1,cap n a z) := by
  refine Prod.ext rfl ?_
  funext i
  change Uncut.thinPile (keep (z.2 i)) = cap n a z i
  rw [cap]
  by_cases m : i < n
  · rw [tab_in _ _ m]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    change Uncut.thinFrame ((keep (z.2 i)).2.2 j) =
      (Archive.canon (Archive.empty F n a) (z.2 i)).2.2 j
    by_cases w : j < (z.2 i).2.1
    · rw [kept _ w]
      simp only [Archive.canon,tab_in _ _ w,Archive.fill,Uncut.thinFrame,Uncut.thinData,
        keepFrame,keepData,h.1 i m j w]
      rfl
    simp only [keep,Archive.canon,tab_out _ _ (le_of_not_gt w)]
    rfl
  rw [tab_out _ _ (le_of_not_gt m)]
  obtain ⟨l,w⟩ := h.2 i (le_of_not_gt m)
  refine Prod.ext l (Prod.ext w ?_)
  funext j
  simp only [Uncut.thinPile,keep,tab_out _ _ (w.trans_le (Nat.zero_le j))]
  rfl

end NR15.Small.Screen.Glaze
