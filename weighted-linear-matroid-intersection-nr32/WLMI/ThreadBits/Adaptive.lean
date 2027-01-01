import WLMI.ThreadBits.Equipment

/-! # Every node of the support-count selector on arbitrary answers -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

open Twin (world)

theorem powered {X : Type} (C : Machine K) (j : ℕ) {x : V} :
    C.safe i (tree (Flag.powerOfTwo (K:=K) (X:=X) j).program) x := by
  rw [BodyHeight.pow_tree]
  exact C.free (Machine.doubling_plain j)

theorem dAdaptive (hn : 0 < n) (hJ : n ≤ 2^J)
    (hc : ∀ s, 0 < s → s ≤ n → Flag.CutBound n l P (some g) s (t+s*m) b c)
    (hh : ∀ s hp hs, SendDense C O i ((hc s hp hs).program (world K))) :
    SendDense C O i ((Flag.adaptive hn hJ hc).program (world K)) := by
  suffices hr : ∀ j, SendDense C O i ((Flag.selector_aux hn hc j).program (world K)) from hr J
  intro j
  induction j with
  | zero => exact hh 1 (by decide) hn
  | succ j ih =>
    intro x hx
    apply JTrace.branch (Flag.testCode j) _ (ih x hx)
      (hh (min n (2^(j+1))) (by positivity) (min_le_left ..) x hx)
    apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    exact powered C j

theorem wAdaptive (hn : 0 < n) (hJ : n ≤ 2^J)
    (hc : ∀ s, 0 < s → s ≤ n → Split.CutBound n r l P (some g) s (t+s*m) b c)
    (hh : ∀ s hp hs, SendWide C O i ((hc s hp hs).program (world K))) :
    SendWide C O i ((Split.adaptive hn hJ hc).program (world K)) := by
  suffices hr : ∀ j, SendWide C O i ((Split.selector_aux hn hc j).program (world K)) from hr J
  intro j
  induction j with
  | zero => exact hh 1 (by decide) hn
  | succ j ih =>
    intro x hx
    apply JTrace.branch (Split.testCode j) _ (ih x hx)
      (hh (min n (2^(j+1))) (by positivity) (min_le_left ..) x hx)
    apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    exact powered C j

end WLMI.ThreadBits
