import WLMI.ThreadBits.TurnResult
import WLMI.Delay.RapidScale

/-! # Terminal dictionaries and the fallback branch of the sparse phase -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c : ℕ}
    {J : Kit K r n h l} {A B : Mat K r n}

set_option maxRecDepth 4096
set_option maxHeartbeats 350000

def InFrame (A B : Mat K r n) (z : Thin K r n) (c : ℕ) :=
  Advance (Delay.start (outer_pos _) (inner_pos _) A) z.1.1 c ∧
  Advance (Delay.start (outer_pos _) (inner_pos _) B) z.1.2 c

theorem InFrame.mono {v : Thin K r n} (h : InFrame A B v c) (hc : c ≤ b) :
    InFrame A B v b := ⟨h.1.mono hc,h.2.mono hc⟩

theorem Sound.output (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (t : ℕ) (F : Shapes) (x : InitIn K r n l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : InFrame A B x.2 c) :
    InFrame A B ((Sparse.phase J t F).run x).1 (c+Layer.limit r n) := by
  let d := Layer.floor r n
  let q := Layer.limit r n
  apply heldOption _ _ _ _ (fun z => InFrame A B z (c+q))
  · exact hx.mono (Nat.le_add_right ..)
  intro z hz
  rw [((Sparse.unpackCode J).spec z).1]
  have he : Reached A B z (c+q) := by
    refine heldRound (Sparse.initCode J d t).program (Sparse.stepCode J d t F) x
      (fun i y => Good A B (c+q-i) y) (fun v => Reached A B v (c+q)) ?_ ?_ hz
    · rw [((Sparse.initCode J d t).spec x).1]
      exact ⟨c,hx,by change c+0 ≤ c+q-q; omega⟩
    · intro i hi y hy
      have hv : c+q-(i+1)+1 = c+q-i := by unfold q; omega
      obtain ⟨_,ho⟩ := hs.preserve L hm d t F (x.1,y) ha hb hy (b:=c+q)
        (show c+q-(i+1)+1 ≤ c+q by unfold q at *; omega)
      rw [hv] at ho
      cases hy' : ((Sparse.stepCode J d t F).run (x.1,y)).1 with
      | inl y' => rw [hy'] at ho; exact ho
      | inr v => rw [hy'] at ho; exact Reached.mono (z:=v) (c:=c+q-i) ho (by omega)
  exact he

end WLMI.ThreadBits.SparseChecks
end
