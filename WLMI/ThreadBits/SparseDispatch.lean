import WLMI.ThreadBits.SparseDecision

/-! # Charging dispatch in each sparse search iteration -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c : ℕ}
    {J : Kit K r n h l} {A B : Mat K r n}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev mLink (r n : ℕ) : Link (Option (Mode r n)) (Option (Mode r n)) :=
  Twin.opt (Twin.opt (ask r n))

abbrev tLink (r n : ℕ) :=
  Twin.sum (Twin.pair (Twin.same (A:=Fin n)) (ask r n)) (Twin.stack (edge r n))

theorem Sound.miss (hs : Sound C J) : plain (tree (Sparse.missCode J).program) = true :=
  cat (fork (cat rfl hs.delI) rfl) rfl

theorem Sound.skip (hs : Sound C J) : plain (tree (Sparse.skipCode J).program) = true :=
  cat (fork (cat rfl hs.delE) rfl) rfl

theorem Sound.dispatch (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (d t : ℕ) (F : Shapes) (x : Arguments J)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : Reached A B x.1.2.1 c) (hc : c+piv x.2 ≤ b) :
    C.safe (historyFee C F r a b) (tree (Sparse.dispatch J d t F))
      ((domainOf (Twin.Proofs.WLMI.Sparse.dispatch C.link J J hm d t F)).repr x) := by
  apply L.sumRepr (mLink r n) (Twin.sum (ask r n) (tLink r n)) x.2 (C.free rfl)
  · exact C.out_snd _
  · exact fun _ _ => C.free rfl
  intro y hy
  apply L.sumRepr (ask r n) (tLink r n) y (C.free rfl)
  · exact C.out_snd _
  · exact fun _ _ => C.free hs.miss
  intro z hz
  apply L.sumRepr (Twin.pair Twin.same (ask r n)) (Twin.stack (edge r n)) z (C.free rfl)
  · exact C.out_snd _
  · exact fun _ _ => C.free hs.skip
  intro s hs'
  rw [hy,hz,hs'] at hc
  apply C.seq
  · apply C.pair _ (C.free rfl)
    apply C.seq (C.free rfl)
    simp only [Sparse.extract,Build.limit]
    threadOut C
    exact hs.undo L hm d t F (x.1.1,s,x.1.2.1) ha hb hx hc
  · exact C.free rfl

theorem Sound.step (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (d t : ℕ) (F : Shapes) (x : StepIn J)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : Reached A B x.2.1 c)
    (hc : c+piv (decideMove J d x.1.1 x.1.2.1 x.2.1 x.2.2.2) ≤ b) :
    C.safe (historyFee C F r a b) (tree (Sparse.stepCode J d t F))
      ((domainOf (Twin.Proofs.WLMI.Sparse.stepCode C.link J J hm d t F)).repr x) := by
  have hr := hx.mono (show c ≤ b by omega)
  have hp := Pending.valid (C:=C) (outer_pos _) (inner_pos _) ha hr.1
  have hq := Pending.valid (C:=C) (outer_pos _) (inner_pos _) hb hr.2
  apply Runs.use _ ⟨C.mono (hs.query L hm d x hp.joint hq.joint) ?_,
    C.repr (p:=Sparse.askCode J d) (Twin.Proofs.WLMI.Sparse.askCode C.link J J hm d) x⟩
  · exact hs.dispatch L hm d t F ((x.1.2.2,x.2.1,x.2.2.1),
      decideMove J d x.1.1 x.1.2.1 x.2.1 x.2.2.2) ha hb hx hc
  · unfold historyFee Pending.updateFee Pending.enlarged
    dsimp only; omega

end WLMI.ThreadBits.SparseChecks
end
