import NR15.Tier.TiCell
import NR15.Tier.SrPostBill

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


def keepData (d : Front.Data F) : Front.Data F :=
  (d.1,fun _ => 0,d.2.2.1,fun _ => 0)

def keepFrame (f : FrameAt F) : FrameAt F :=
  (f.1,f.2.1,f.2.2.1,keepData f.2.2.2.1,f.2.2.2.2)

def keep (u : Pile F) : Pile F :=
  (u.1,u.2.1,tab ((blankPile F).2.2 0) u.2.1 (fun i => keepFrame (u.2.2 i)))

def smooth (z : Cabinet F) : Cabinet F :=
  (z.1,fun i => keep (z.2 i))

theorem kept (u : Pile F) (t : k < u.2.1) : (keep u).2.2 k = keepFrame (u.2.2 k) :=
  tab_in ((blankPile F).2.2 0) (fun i => keepFrame (u.2.2 i)) t

theorem kept_top (u : Pile F) (e : 0 < u.2.1) :
    (keep u).top = (u.top.1,u.top.2.1,u.top.2.2.1,keepData u.top.2.2.2) := by
  change Pile.datum ((keep u).2.2 (u.2.1-1)) = _
  rw [kept u (Nat.sub_lt e Nat.one_pos)]
  rfl

theorem scalars (u : Pile F) : SameScalars u (keep u) := by
  refine ⟨rfl,rfl,?_⟩
  intro i e;rw [item,item,kept _ e];rfl

theorem same (m : Pile.Same u v) : Pile.Same (keep u) (keep v) := by
  refine ⟨m.len,m.height,?_⟩
  intro i h
  rw [kept u h,kept v (h.trans_eq m.height),m.cells i h]

theorem prev (m : Pile.Same u v.pop) (e : 0 < v.2.1) :
    Pile.Same (keep u) (keep v).pop := by
  apply (same m).trans
  refine ⟨?_,rfl,?_⟩
  · change v.top.1 = (keep v).top.1
    rw [kept_top v e]
  intro i h
  change i < v.pop.2.1 at h
  change (keep v.pop).2.2 i = (keep v).2.2 i
  rw [kept v.pop h,kept v (lt_of_lt_of_le h (Nat.sub_le _ _))];rfl

theorem sums (m : Pile.Sums k u) : Pile.Sums k (keep u) := by
  intro j e
  rw [← (scalars u).same e,← (scalars u).same (Nat.le_of_lt e),kept u e]
  exact m _ e

theorem trueDepth (m : TrueDepth u) : TrueDepth (keep u) := by
  refine ⟨m.head,fun i e => ?_⟩
  rw [kept u e]
  exact m.below i e

theorem old (u : Pile F) (i j : Fin n) (w : ℤ) :
    originalPrice i j w (keep u) = originalPrice i j w u := by
  have b : buried i (keep u) = buried i u := by
    unfold buried
    refine sum_congr rfl ?_
    intro k l
    rw [kept u (mem_range.mp l)]
    rfl
  rw [originalPrice,b];rfl

end NR15.Small.Screen.Glaze
