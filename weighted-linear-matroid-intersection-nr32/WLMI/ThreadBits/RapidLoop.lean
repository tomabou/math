import WLMI.ThreadBits.RapidCycle
import WLMI.ThreadBits.RapidUnload

/-! # Repeated distance phases and the terminal history -/
noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Rapid WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open SparseChecks (InFrame)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c N k j : ℕ}
    {J : Kit K r n N h k l} {A B : Mat K r n} {F : Shapes}

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def count (r n : ℕ) := (r+1)*Layer.limit r n

theorem Ready.turn (hp : Ready C J F a (count r n) j) (L : Laws C) (x : Rapid.Input K r n N l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (i : ℕ) (hi : i < r+1) (y : Desk K r n)
    (hy : InFrame A B y.1 ((r+1-(i+1))*Layer.limit r n)) :
    C.safe j (tree (Rapid.step J F)) ((input hp.twin).repr (x.1,y)) ∧
    Sum.elim (fun z => InFrame A B z.1 ((r+1-i)*Layer.limit r n))
      (fun z => InFrame A B z.1 (count r n)) ((Rapid.step J F).run (x.1,y)).1 := by
  have he : (r+1-(i+1))*Layer.limit r n + Layer.limit r n = (r+1-i)*Layer.limit r n := by
    rw [← Nat.succ_mul,show (r+1-(i+1)).succ = r+1-i by omega]
  have hv := hp.step L (x.1,y) ha hb hy
    (show (r+1-(i+1))*Layer.limit r n + Layer.limit r n ≤ count r n by
      rw [he]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  rw [he] at hv
  exact hv

theorem Ready.loop (hp : Ready C J F a (count r n) j) (L : Laws C) (x : Rapid.Input K r n N l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a) (hx : InFrame A B x.2.1 0) :
    C.safe j (tree (Rapid.loopCode J F)) ((input hp.twin).repr x) ∧
    ∀ z, ((Rapid.loopCode J F).run x).1 = some z → InFrame A B z.1 (count r n) := by
  let P (i : ℕ) (y : Desk K r n) := InFrame A B y.1 ((r+1-i)*Layer.limit r n)
  have hs : P (r+1) x.2 := hx.mono (Nat.zero_le _)
  constructor
  · refine L.roundAt (a:=.atom .snd) (Twin.Proofs.WLMI.Rapid.step C.link J J hp.twin F)
      x x.2 (Runs.plain rfl (by threadOut C; rfl)) P hs ?_
    intro i hi y hy
    obtain ⟨hy',ho⟩ := hp.turn L x ha hb i hi y hy
    refine ⟨hy',?_⟩
    intro z he
    rw [he] at ho
    exact ho
  · intro z hz
    refine heldRound (.atom .snd) (Rapid.step J F) x P
      (fun z => InFrame A B z.1 (count r n)) hs ?_ hz
    exact fun i hi y hy => (hp.turn L x ha hb i hi y hy).2

end WLMI.ThreadBits.RapidChecks
end
