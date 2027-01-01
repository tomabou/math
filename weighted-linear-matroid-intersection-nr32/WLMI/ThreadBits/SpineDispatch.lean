import WLMI.ThreadBits.SpineDecision
import WLMI.ThreadBits.SparseDispatch

/-! # Dispatch after a narrow query -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value)
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open SparseChecks (mLink ask edge tLink)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem Sound.miss (hs : Sound J) (r l : ℕ) : plain (tree (Spine.missCode J (r:=r) (l:=l)).program) = true :=
  cat (fork (cat rfl (hs.delI r l)) rfl) rfl

theorem Sound.skip (hs : Sound J) (r l : ℕ) : plain (tree (Spine.skipCode J (r:=r) (l:=l)).program) = true :=
  cat (fork (cat rfl (hs.delE r l)) rfl) rfl

theorem Sound.dispatch (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (d t : ℕ) (hh : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j) (x : Arguments J r l)
    (ha : Height.Table C.g A a)
    (hx : Reached A x.1.2.1 c) (hc : c+Sparse.piv x.2 ≤ b) :
    C.safe j (tree (Spine.dispatch J d t M))
      ((domainOf (Twin.Proofs.WLMI.Spine.dispatch C.link J J hm d t M M hh.twin)).repr x) := by
  apply L.sumRepr (mLink n (n+n)) (Twin.sum (ask n (n+n)) (tLink n (n+n))) x.2 (C.free rfl)
  · exact C.out_snd _
  · exact fun _ _ => C.free rfl
  intro y hy
  apply L.sumRepr (ask n (n+n)) (tLink n (n+n)) y (C.free rfl)
  · exact C.out_snd _
  · exact fun _ _ => C.free (hs.miss r l)
  intro z hz
  apply L.sumRepr (Twin.pair Twin.same (ask n (n+n))) (Twin.stack (edge n (n+n))) z (C.free rfl)
  · exact C.out_snd _
  · exact fun _ _ => C.free (hs.skip r l)
  intro s hs'
  rw [hy,hz,hs'] at hc
  apply C.seq
  · apply C.pair _ (C.free rfl)
    apply C.seq (C.free rfl)
    simp only [Spine.extract,Build.limit]
    threadOut C
    exact hs.undo L hm d t hh (x.1.1,s,x.1.2.1) ha hx hc
  · exact C.free rfl

theorem Sound.step (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (d t : ℕ) (hh : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j) (x : StepIn J r l)
    (ha : Height.Table C.g A a)
    (hx : Reached A x.2.1 c)
    (hc : c+Sparse.piv (decideMove J d x.1.1 x.1.2.1 x.2.1 x.2.2.2) ≤ b) :
    C.safe j (tree (Spine.stepCode J d t M))
      ((domainOf (Twin.Proofs.WLMI.Spine.stepCode C.link J J hm d t M M hh.twin)).repr x) := by
  have hr := hx.mono (show c ≤ b by omega)
  have hp := Pending.valid (C:=C) (outer_pos _) (inner_pos _) ha hr
  apply Runs.use _ ⟨C.mono (hs.query L hm d x hp.joint) hh.le,
    C.repr (p:=Spine.askCode J (r:=r) (l:=l) d) (Twin.Proofs.WLMI.Spine.askCode C.link J J hm d) x⟩
  · exact hs.dispatch L hm d t hh ((x.1.2.2,x.2.1,x.2.2.1),
      decideMove J d x.1.1 x.1.2.1 x.2.1 x.2.2.2) ha hx hc

end WLMI.ThreadBits.SpineChecks
end
