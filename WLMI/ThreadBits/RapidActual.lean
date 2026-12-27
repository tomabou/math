import WLMI.ThreadBits.RapidOpen

/-! # Concrete kits in the dense repeated-tape search -/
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

open Scanning (RunsPair shadow Protocol Devices)

def price (C : Machine K) (F : Shapes) (n r N h k a : ℕ) :=
  historyFee C F r a (count r n) + openFee C n r N h k (Pending.cellsFee C r a (count r n))

theorem concrete (L : Laws C) (R : RunsPair C) (hr : 0 < r) (hn : r ≤ n)
    (hd : n+r+r < 2^k) (hs : (k+1)*2^k ≤ N) (hh : N ≤ 2^h)
    (l : ℕ) (F : Shapes) (a : ℕ) :
    Ready C (Rapid.kit hr hn hd hs hh l) F a (count r n) (price C F n r N h k a) := by
  let J := Rapid.kit (K:=K) hr hn hd hs hh l
  have hm := Twin.Proofs.WLMI.Rapid.kit C.link hr hn hd hs hh l
  have ht := Twin.Proofs.WLMI.Rapid.kit (shadow C) hr hn hd hs hh l
  have he : n+r ≤ N := J.size
  have ho : n+r ≤ 2^h := he.trans hh
  have ha : Devices J.blue := Scanning.devices (by omega) he ho
  have hu : Protocol J.row := Scanning.oracle hr (by omega) (by omega)
  refine ⟨hm,SparseChecks.sound L hr hn (by omega) l,Nat.le_add_right ..,?_⟩
  intro x A B ha' hb' hx
  have hs' := Pending.valid (C:=C) (outer_pos _) (inner_pos _) ha' hx.1
  have ht' := Pending.valid (C:=C) (outer_pos _) (inner_pos _) hb' hx.2
  exact C.mono (openCode L R (J:=J) hm ht (ha.ops k hs hh) hu x hs'.joint ht'.joint)
    (Nat.le_add_left ..)

end WLMI.ThreadBits.RapidChecks
end
