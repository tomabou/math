import WLMI.ThreadBits.SpineRound
import WLMI.ThreadBits.TurnResult

/-! # Terminal dictionary and the fallback branch of the spine phase -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.PivotBits.Near (Advance)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)}

set_option maxRecDepth 4096
set_option maxHeartbeats 350000

def InFrame (A : Mat K n (n+n)) (z : Card K n) (c : ℕ) :=
  Advance (Delay.start (outer_pos _) (inner_pos _) A) z.1 c

theorem InFrame.mono {v : Card K n} (h : InFrame A v c) (hc : c ≤ b) :
    InFrame A v b := Advance.mono h hc

theorem Sound.output (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (t : ℕ) (hh : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j)
    (x : InitIn K n r l) (ha : Height.Table C.g A a)
    (hx : InFrame A x.2.1 c) (hc : c+Spine.steps n ≤ b) :
    InFrame A ((Spine.phase J t M).run x).1 (c+Spine.steps n) := by
  let d := Spine.bound n
  let q := Spine.steps n
  apply heldOption _ _ _ _ (fun z => InFrame A z (c+q))
  · exact hx.mono (Nat.le_add_right ..)
  intro z hz
  rw [((Spine.unpackCode J).spec z).1]
  have he : Reached A z (c+q) := by
    refine heldRound (Spine.initCode J d).program (Spine.stepCode J d t M) x
      (fun i y => Good A (c+q-i) y) (fun v => Reached A v (c+q)) ?_ ?_ hz
    · rw [((Spine.initCode J d).spec x).1]
      exact ⟨c,hx,by change c+0 ≤ c+q-q; omega⟩
    · intro i hi y hy
      have hv : c+q-(i+1)+1 = c+q-i := by unfold q; omega
      obtain ⟨_,ho⟩ := hs.preserve L hm d t hh (x.1,y) ha hy
        (show c+q-(i+1)+1 ≤ b by unfold q at *; omega)
      rw [hv] at ho
      cases hy' : ((Spine.stepCode J d t M).run (x.1,y)).1 with
      | inl y' => rw [hy'] at ho; exact ho
      | inr v => rw [hy'] at ho; exact Reached.mono (z:=v) (c:=c+q-i) ho (by omega)
  exact he

end WLMI.ThreadBits.SpineChecks
end
