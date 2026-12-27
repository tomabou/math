import WLMI.ThreadBits.SparseEdits
import WLMI.ThreadBits.PopLaw

/-! # Every pivot in an arbitrary erased sparse unwind -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value)
open WLMI.PivotBits.Near (Advance)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c : ℕ}
    {J : Kit K r n h l} {A B : Mat K r n}

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

abbrev Mirror (C : Machine K) (J : Kit K r n h l) :=
  Twin.Records.WLMI.Sparse.Kit C.link J J

abbrev source (hm : Mirror C J) (d t : ℕ) (F : Shapes) :=
  domainOf (Twin.Proofs.WLMI.Sparse.undoCode C.link J J hm d t F)

abbrev dest (hm : Mirror C J) (d t : ℕ) (F : Shapes) :=
  codomainOf (Twin.Proofs.WLMI.Sparse.undoCode C.link J J hm d t F)

def Reached (A B : Mat K r n) (z : Sparse.State J) (c : ℕ) : Prop :=
  Advance (Delay.start (outer_pos _) (inner_pos _) A) z.1.1.1 c ∧
  Advance (Delay.start (outer_pos _) (inner_pos _) B) z.1.1.2 c

theorem Reached.mono {z : Sparse.State J} (hz : Reached A B z c) (hc : c ≤ b) : Reached A B z b :=
  ⟨hz.1.mono hc,hz.2.mono hc⟩

theorem Reached.pop (d t : ℕ) (F : Shapes) (x : RewindIn J)
    (u : Triple r n) (us : Stack r n) {z : Sparse.State J} (hz : Reached A B z c) :
    Reached A B ((Sparse.popCode J d t F).run (x,u,us,z)).1 (c+1) := by
  change Reached A B (((Sparse.moveCode J).meter.seq (Sparse.commitCode J d t F)).program.run
    (x,u,us,z)).1 _
  rw [(((Sparse.moveCode J).meter.seq (Sparse.commitCode J d t F)).spec (x,u,us,z)).1]
  exact ⟨hz.1.trans ⟨[(u.1,u.2.2)],le_rfl,rfl⟩,hz.2.trans ⟨[(u.2.1,u.2.2)],le_rfl,rfl⟩⟩

theorem Sound.undo (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (d t : ℕ) (F : Shapes) (x : RewindIn J)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : Reached A B x.2.2 c) (hc : c+x.2.1.length ≤ b) :
    C.safe (historyFee C F r a b) (tree (Sparse.undoCode J d t F)) ((source hm d t F).repr x) := by
  apply L.pop (Twin.Proofs.WLMI.Sparse.popCode C.link J J hm d t F) x x.2.1 x.2.2
    _ _ (fun s z => ∃ i, Reached A B z i ∧ i+s.length ≤ b) ⟨c,hx,hc⟩
  · intro u us z hz
    obtain ⟨i,hi,hl⟩ := hz
    rw [List.length_cons] at hl
    have hr := hi.mono (show i ≤ b by omega)
    have hp := Pending.valid (C:=C) (outer_pos _) (inner_pos _) ha hr.1
    have hq := Pending.valid (C:=C) (outer_pos _) (inner_pos _) hb hr.2
    exact ⟨hs.pop L d t F hp hq u rfl rfl, i+1, hi.pop d t F x u us,by omega⟩
  · exact Runs.plain rfl (by threadOut C; rfl)
  · exact Runs.plain rfl (by threadOut C; rfl)

end WLMI.ThreadBits.SparseChecks
end
