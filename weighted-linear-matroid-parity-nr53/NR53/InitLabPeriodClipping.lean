import NR53.InitLabPeriodLift
import NR53.InitLabPeriodRecount

/-! Reissuing all frames above one designated bottom card preserves their additive prefix summaries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h g : Pile F} {i j k a b : Fin n}

def replayUpper (i d : ℕ) (h : Pile F) :=
  scan (blankPile F) (fun k => restoreLevel i h (d-(k+1))) d

theorem over_succ (i d : ℕ) (h : Pile F) :
    replayUpper i (d+1) h =
      Pile.add (replayUpper i d (Pile.pop h)) h.1 (Pile.top h).2.1
        (Pile.top h).2.2.1 (Pile.top h).2.2.2 i := by
  have main (k : ℕ) (a : k ≤ d) :
      scan (blankPile F) (fun t => restoreLevel i h (d+1-(t+1))) k =
      scan (blankPile F) (fun t => restoreLevel i (Pile.pop h) (d-(t+1))) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [scan,scan,ih (by omega),restore_pop,
        show d+1-(k+1) = d-(k+1)+1 by omega]
  unfold replayUpper
  rw [scan,main d le_rfl,Nat.sub_self]
  rfl

theorem over_height (i d : ℕ) (h : Pile F) :
    (replayUpper i d h).2.1 = d := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [over_succ,Pile.add]
    exact congrArg Nat.succ (ih _)

theorem over_sums (i d : ℕ) (h : Pile F) : Pile.Sums i (replayUpper i d h) := by
  induction d generalizing h with
  | zero => exact Pile.Sums.empty rfl
  | succ d ih =>
    rw [over_succ]
    exact (ih _).add _ _ _ _

theorem over_same (i d : ℕ) (q : Pile.Same h g) (a : d ≤ h.2.1) :
    replayUpper i d h = replayUpper i d g := by
  induction d generalizing h g with
  | zero => rfl
  | succ d ih =>
    have t : 0 < h.2.1 := by omega
    rw [over_succ,over_succ,ih (q.prev t) (show d ≤ h.2.1-1 by omega),q.len,q.last t]

theorem over_depth (i d : ℕ) (h : Pile F) (v : TrueDepth h)
    (a : d ≤ h.2.1) : TrueDepth (replayUpper i d h) := by
  induction d generalizing h with
  | zero =>
    change TrueDepth (blankPile F)
    exact ⟨by simp [blankPile],by simp [TrueBelow,blankPile]⟩
  | succ d ih =>
    have b : 0 < h.2.1 := by omega
    rw [over_succ]
    exact (ih _ (v.below.pop b) (show d ≤ h.2.1-1 by omega)).add
      (Nat.pos_of_ne_zero (mt v.head.mp b.ne')) _ _ _ _

/-! A virtual bottom is omitted from the postorder packet. Higher entries still have their exact original pivot and numerical data. -/
section

def clipped (i : ℕ) (b : Bool) (h : Pile F) : Pile F :=
  if b then replayUpper i (h.2.1-1) h else h

variable (r₀ : ℕ) (b₀ : Bool)

theorem clip_same (w : Pile.Same h g) :
    Pile.Same (clipped r₀ b₀ h) (clipped r₀ b₀ g) := by
  cases b₀
  · exact w
  rw [clipped,clipped,ite_eq_left rfl,ite_eq_left rfl,
    over_same r₀ _ w (Nat.sub_le ..),w.height]
  exact Pile.Same.refl _

theorem clip_height : (clipped r₀ b₀ h).2.1 = h.2.1-(if b₀ then 1 else 0) := by
  cases b₀
  · exact (Nat.sub_zero _).symm
  exact over_height ..

theorem clip_sums (w : Pile.Sums r₀ h) : Pile.Sums r₀ (clipped r₀ b₀ h) := by
  cases b₀
  · exact w
  exact over_sums r₀ (h.2.1-1) h

theorem clip_depth (v : TrueDepth h) : TrueDepth (clipped r₀ b₀ h) := by
  cases b₀
  · exact v
  exact over_depth _ _ _ v (Nat.sub_le ..)

structure Retains (h g : Pile F) : Prop where
  positive : 0 < g.2.1
  len : g.1 = h.1
  data : (Pile.top g).2 = (Pile.top h).2

theorem clip_above (a : 0 < h.2.1) (v : b₀ = true → 1 < h.2.1) :
    Retains h (clipped r₀ b₀ h) ∧
      Pile.Same (clipped r₀ b₀ (Pile.pop h)) (Pile.pop (clipped r₀ b₀ h)) := by
  cases b₀
  · exact ⟨⟨a,rfl,rfl⟩,Pile.Same.refl _⟩
  specialize v rfl
  rw [clipped,clipped,ite_eq_left rfl,ite_eq_left rfl,
    show h.2.1-1 = (Pile.pop h).2.1-1+1 by change _ = h.2.1-1-1+1;omega,
    over_succ]
  exact ⟨⟨Nat.zero_lt_succ _,rfl,by rw [Pile.top_add]⟩,Pile.previous ..⟩

end

end NR53.Branched.Rescan.Period
