import WLMI.ThreadBits.RibbonProbe

/-! # Charging both endpoints of an interval query -/
noncomputable section
namespace WLMI.ThreadBits.TotalTrees
open WLMI.Model WLMI.Ribbon WLMI.History
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n h b : ℕ}
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {d l : ℕ} {T : Ribbon.Forest K n h} {x : V} {v : Delay.Vec K d}

theorem Plain.pref (ht : Plain T) (L : Laws C) (l : ℕ)
    (hx : x.fst.snd = (Pending.vec C d).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Ribbon.prefCode T (d:=d) (l:=l)).program) x := by
  apply C.branch (C.free rfl) (C.free rfl)
  apply L.option _ (fun _ => C.free rfl) (fun _ _ => C.free rfl)
  apply L.option (C.free rfl) (fun _ => C.free rfl)
  intro z _
  apply C.seq _ (C.free rfl)
  apply C.seq (C.free rfl)
  apply ht.digest l _ hv
  threadOut C
  exact hx

theorem Plain.diff (ht : Plain T) (L : Laws C) (l : ℕ)
    (hx : x.fst.fst.snd = (Pending.vec C d).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Ribbon.diffCode T (d:=d) (l:=l)).program) x := by
  apply C.seq _ (C.free rfl)
  apply C.pair <;> apply C.seq (C.free rfl) <;> apply ht.pref L l _ hv <;> threadOut C <;> exact hx

theorem Plain.blank (ht : Plain T) (L : Laws C) (l : ℕ)
    (hx : x.fst.snd = (Pending.vec C d).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) (z : V) :
    C.safe b (tree (Ribbon.blankCode T (d:=d) (l:=l)).program) (.prod x z) := by
  apply C.branch _ (C.free rfl) (C.free rfl)
  apply C.fold_all (C.free rfl)
  intro i u
  apply C.branch _ (C.free rfl) (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.seq (C.free rfl)
  apply ht.diff L l _ hv
  threadOut C
  exact hx

theorem Plain.range (ht : Plain T) (L : Laws C) (l : ℕ)
    (hx : x.snd.fst.snd = (Pending.vec C d).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Ribbon.rangeCode T (d:=d) (l:=l)).program) x := by
  apply L.option _ (fun _ => C.free rfl) (fun _ _ => C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.seq (C.free rfl)
  erw [C.out_snd]
  exact bisect L (P:=fun z : RangeIn T d l => Ribbon.blank T z.1.1 z.1.2 z.2.1 z.2.2)
    (Ribbon.blankCode T) (ht.blank (x:=x.snd) L l hx hv) h

end WLMI.ThreadBits.TotalTrees
end
