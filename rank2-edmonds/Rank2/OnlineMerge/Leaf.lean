import Rank2.OnlineMerge.Columns
import Rank2.OnlineMerge.RopeBound
import Rank2.Merge.End

/-! One-variable solution by testing the ordered product. Arithmetic
indices k and c are respectively the radix and the fixed rank bound. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast OnlineFast
variable {k n m d t u c r : ℕ}

noncomputable def bottom (k t c u r : ℕ) (hn : Dyad n) (hm : Dyad m) (hd : m ≤ d) :
    Proc d t 1 c u r :=
  endpoint t u hm.pos hd (rope k d r (Test.size c) n hn) (multi k d m hm)

def bottomEC (T : Template c) (hk : 2 ≤ k) (t u r : ℕ)
    (hn : Dyad n) (hm : Dyad m) (hd : m ≤ d) :
    EC (bottom k t c u r hn hm hd) 512 384 := by
  emit_ec [colRun T,ropeEC hk,multiEC hk,@seekEC]

theorem read_bottom (k t c u r : ℕ) (hn : Dyad n) (hm : Dyad m) (hd : m ≤ d) :
    AtLeast (bottom k t c u r hn hm hd) m := by
  unfold bottom endpoint Merge.nonzero
  apply AtLeast.weaken (AtLeast.seq (AtLeast.none _) (AtLeast.seq
    (AtLeast.seq (AtLeast.none _) (read_hit _ _ _)) (AtLeast.none _)))
  omega

def size (c t u : ℕ) := ceiling (Test.size c * ceiling (space t u))

theorem space_pos (t u : ℕ) : 0 < space t u := by unfold space width; positivity

theorem size_bound (c t u : ℕ) : size c t u ≤ capacity c*space t u := by
  have hn := (rounded (space_pos t u)).2
  have hm := (rounded (Nat.mul_pos (show 0 < Test.size c from Nat.succ_pos _)
    (dyad (space t u)).pos)).2
  exact hm.trans ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hn)).trans_eq
    (by unfold capacity;ring))

noncomputable def leaf (k d t c u r : ℕ) : Proc d t 1 c u r :=
  if h : capacity c*space t u ≤ d then bottom k t c u r (dyad (space t u))
    (dyad _) ((size_bound c t u).trans h)
  else .tab fun _ => .lit false

def leafEC (T : Template c) (hk : 2 ≤ k) (d t u r : ℕ) :
    EC (leaf k d t c u r) 514 389 := by
  unfold leaf capacity Test.size
  apply EC.branchD (a:=388) (b:=8)
  · intro h
    have hd := (size_bound c t u).trans h
    have hr : AtLeast (bottom k t c u r (dyad (space t u)) (dyad _) hd)
        (size c t u) := read_bottom k t c u r _ _ hd
    have ht : Test.size c*ceiling (space t u) ≤ size c t u := ceiling_bound _
    have hx : space t u ≤ size c t u := (ceiling_bound _).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < Test.size c from Nat.succ_pos _)).trans ht)
    refine roundEC (c:=513) (a:=386) (space t u) ?_ (AtLeast.weaken hr hx)
    intro _ n _ hn
    have hn' : Dyad n := hn ▸ dyad _
    refine roundEC (c:=512) (a:=384) (Test.size c*n) ?_
      (AtLeast.weaken hr (by rw [← hn];exact ht))
    intro _ m _ hm
    have hm' : Dyad m := hm ▸ dyad _
    have hd' : m ≤ d := by rw [← hm,← hn];exact hd
    exact (bottomEC T hk t u r hn' hm' hd').adjust (by subst hm hn; rfl)
  · intro _
    emit_ec

end Rank2.OnlineMerge
