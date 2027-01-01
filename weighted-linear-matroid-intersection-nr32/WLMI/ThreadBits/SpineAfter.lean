import WLMI.ThreadBits.WidePack
import WLMI.ThreadBits.SavedJet
import WLMI.ThreadBits.SpineOutput
import WLMI.Uniformity.TwinWide

/-! # Executed spine phase and its typed history through the final projections -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss WLMI.LV
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.PivotBits.Near (Advance)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c N k : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)} {G : Three.Gear n N h k} {P : Spine.Panel K n r}

set_option maxRecDepth 4096
set_option maxHeartbeats 90000

abbrev blend (hm : Mirror C J) (hh : Ready C M a b j) :=
  jetDomain (Twin.Proofs.WLMI.Spine.after C.link J J hm M M hh.twin)

def Seen (A : Mat K n (n+n)) (P : Spine.Panel K n r) (x : Data K n r) (c : ℕ) :=
  x.2.1 = P ∧ InFrame A x.2.2.1 c

theorem Seen.mono {x : Data K n r} (h : Seen A P x c) (hc : c ≤ b) : Seen A P x b :=
  ⟨h.1,h.2.mono hc⟩

theorem layoutPlain (i : Fin n) : plain (tree (Spine.layoutCode (K:=K) (r:=r) i).program) :=
  cat rfl (fork rfl (cat rfl (fork (cat rfl (Wide.slots i)) (cat (fork (cat rfl (Wide.slots i)) rfl) rfl))))

theorem Sound.after (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (hh : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j)
    (x : Blend K n r) (ha : Height.Table C.g A a)
    (hx : Seen A P x.1 c) (hc : c+Spine.steps n ≤ b) :
    JTrace C j (Spine.after J M) ((blend hm hh).repr x) ∧
    ∀ v : (Spine.after J M).Space,
      Seen A P (Height.Flow.out (Spine.after J M) x v) (c+Spine.steps n) := by
  let i : Fin n := ⟨0,J.pos⟩
  refine JTrace.saved (C:=C) (Spine.branchCode i) (Spine.phase J (Layer.top n (n+n)) M)
    Spine.outputCode (Twin.Proofs.WLMI.Spine.branchCode C.link i)
    x (fun y => Seen A P y (c+Spine.steps n)) (fork rfl (fork rfl (cat rfl (layoutPlain i)))) rfl ?_
  intro v
  have hv : InFrame A (Spine.branchIn i x v).2.1 c := hx.2
  have hd : Arrived A (Spine.branchIn i x v) c := hx.2
  exact ⟨hs.phase L hm (Layer.top n (n+n)) hh (Spine.branchIn i x v) ha hd hc,
    hx.1,hs.output L hm (Layer.top n (n+n)) hh (Spine.branchIn i x v) ha hv hc⟩

end WLMI.ThreadBits.SpineChecks
end
