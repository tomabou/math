import WLMI.ThreadBits.EpochStep

/-! # Adaptive menu selection and mixed stock for the two journal products -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {W : Menu.Supply n d k h l χ}

theorem dispatch {X Y : Type} (c : Fin (n+1) → Cmd K X Y) (h a : ℕ) (x y : V)
    (hc : ∀ i, C.safe j (tree (c i)) x) :
    C.safe j (tree (Weave.dispatchCode (.seq (.atom .fst) (c 0)) c h a)) (.prod x y) := by
  induction h generalizing a with
  | zero =>
    unfold Weave.dispatchCode
    simp only [Nat.recAux]
    change C.safe j (tree (if ha : a < n+1 then Cmd.seq (.atom .fst) (c ⟨a,ha⟩) else Cmd.seq (.atom .fst) (c 0))) (.prod x y)
    split <;> apply C.seq (C.free rfl) <;> erw [C.out_fst] <;> exact hc _
  | succ h ih =>
    unfold Weave.dispatchCode
    simp only [Nat.recAux]
    exact C.branch (C.free rfl) (ih _) (ih _)

theorem choose (W : Menu.Supply n d k h l χ) (T : ℕ) (x : V)
    (hc : ∀ i, C.safe j (tree (Menu.casesAt (K:=K) W T i)) x) :
    C.safe j (tree (Menu.program (K:=K) W T)) x := by
  apply C.seq (C.free rfl)
  erw [C.out_pair,C.out_copy]
  exact dispatch _ _ _ _ _ hc

theorem column (hs : Mixed.Stock C α b j W.stock) (x : ℕ) (hx : n ≤ x) (he : x ≤ n+n) :
    Mixed.Ready C α b j ((W.column x hx he).get (world K)) :=
  (hs (W.hn.trans_le hx) W.positive W.pos (by have := W.rows; omega) W.cols
    (((Nat.pow_le_pow_left (show k ≤ 2*k by omega) _).trans W.wide).trans
      (Nat.pow_le_pow_left hx _)) (W.panel (by omega))).1.limit (by unfold Menu.pressFee; gcongr)

theorem press (hs : Mixed.Stock C α b j W.stock) :
    Panels.Ready C α (W.press (world K)) b j :=
  ⟨W.press_ok (world K) (world K) C.link,column (W:=W) hs n le_rfl (by omega),
    column (W:=W) hs (n+n) (by omega) le_rfl⟩

end WLMI.ThreadBits.EpochChecks
end
