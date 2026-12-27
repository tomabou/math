import WLMI.ThreadBits.SpineEdit
import WLMI.ThreadBits.SparsePotential

/-! # The actual unwind for single-dictionary support searches -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value)
open WLMI.PivotBits.Near (Advance)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

abbrev source (hm : Mirror C J) (hh : Ready C M a b j) (d t : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Spine.undoCode C.link J J hm d t M M hh.twin)

def Reached (A : Mat K n (n+n)) (z : Cache J r l) (c : ℕ) : Prop :=
  Advance (Delay.start (outer_pos _) (inner_pos _) A) z.1.1.1 c

theorem Reached.mono {z : Cache J r l} (hz : Reached A z c) (hc : c ≤ b) : Reached A z b :=
  Advance.mono hz hc

theorem Reached.pop (d t : ℕ) (M : Motor K n r h l) (x : RewindIn J r l)
    (u : Triple n (n+n)) (us : Stack n (n+n)) {z : Cache J r l} (hz : Reached A z c) :
    Reached A ((Spine.popCode J d t M).run (x,u,us,z)).1 (c+1) := by
  change Reached A (((Spine.moveCode J).meter.seq (Spine.commitCode J M d t)).program.run
    (x,u,us,z)).1 _
  rw [(((Spine.moveCode J).meter.seq (Spine.commitCode J M d t)).spec (x,u,us,z)).1]
  exact Advance.trans hz ⟨[(u.1,u.2.2)],le_rfl,rfl⟩

theorem Sound.undo (hs : Sound J) (L : Laws C) (hm : Mirror C J) (d t : ℕ)
    (hh : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j)
    (x : RewindIn J r l) (ha : Height.Table C.g A a)
    (hx : Reached A x.2.2 c) (hc : c+x.2.1.length ≤ b) :
    C.safe j (tree (Spine.undoCode J d t M)) ((source hm hh d t).repr x) := by
  apply L.pop (Twin.Proofs.WLMI.Spine.popCode C.link J J hm d t M M hh.twin) x x.2.1 x.2.2
    _ _ (fun s z => ∃ i, Reached A z i ∧ i+s.length ≤ b) ⟨c,hx,hc⟩
  · intro u us z hz
    obtain ⟨i,hi,hl⟩ := hz
    rw [List.length_cons] at hl
    have hr := hi.mono (show i ≤ b by omega)
    have hp := Pending.valid (C:=C) (outer_pos _) (inner_pos _) ha hr
    exact ⟨hs.pop hh d t hp u rfl rfl, i+1, hi.pop d t M x u us,by omega⟩
  · exact Runs.plain rfl (by threadOut C; rfl)
  · exact Runs.plain rfl (by threadOut C; rfl)

theorem Reached.unwind (d t : ℕ) (M : Motor K n r h l) (x : RewindIn J r l)
    (s : Stack n (n+n)) {z : Cache J r l} (hz : Reached A z c) :
    Reached A (unwindRun (Spine.popRun J d t M x) s z).1 (c+s.length) := by
  induction s generalizing z c with
  | nil => exact hz
  | cons u us ih =>
    rw [List.length_cons,← add_assoc,add_right_comm c]
    simp only [unwindRun,addCost]
    exact ih (z:=(Spine.popRun J d t M x u us z).1) (c:=c+1) (hz.pop d t M x u us)

theorem Reached.undo (d t : ℕ) (M : Motor K n r h l) (x : RewindIn J r l)
    (hz : Reached A x.2.2 c) :
    Reached A ((Spine.undoCode J d t M).run x).1 (c+x.2.1.length) := by
  simp only [Spine.undoCode,Cmd.run,Atom.ticks,addCost]
  exact hz.unwind d t M x x.2.1

end WLMI.ThreadBits.SpineChecks
end
