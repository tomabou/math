import WLMI.ThreadBits.SpineTurn

/-! # All narrow distance phases from the newly created single dictionary -/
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
set_option maxHeartbeats 350000

variable {p : ℕ}

def count (n : ℕ) := (n+1)*Spine.steps n

theorem Paid.rounds (h : Paid C G J M p a (count n) j) (L : Laws C)
    (x : Data K n r) (hp : Height.Table C.g (Matrix.of P.2) p) (ha : Height.Table C.g A a)
    (hx : Seen A P x 0) :
    JTrace C j (Spine.rounds G J M (n+1)) ((data C n r ⟨0,J.pos⟩).repr x) := by
  refine JTrace.iterate L (Twin.Proofs.WLMI.Spine.turn C.link G J J h.hm M M h.motor.twin)
    Spine.doneTestCode (fun i y => Seen A P y ((n+1-i)*Spine.steps n)) x
    (hx.mono (Nat.zero_le _)) ?_
  intro i hi y hy
  have he : (n+1-(i+1))*Spine.steps n + Spine.steps n = (n+1-i)*Spine.steps n := by
    rw [← Nat.succ_mul, show (n+1-(i+1)).succ = n+1-i by omega]
  have hv := h.turn L y hp ha hy
    (show (n+1-(i+1))*Spine.steps n + Spine.steps n ≤ count n by
      rw [he]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  rw [he] at hv
  exact ⟨C.free rfl,hv⟩

abbrev given (C : Machine K) (hn : 0 < n) (r : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Spine.begin C.link (r:=r) hn)

theorem Paid.digit (h : Paid C G J M p a (count n) j) (L : Laws C)
    (x : Wt (n+n) × Spine.Panel K n r × Config K n (n+n))
    (hp : Height.Table C.g (Matrix.of x.2.1.2) p)
    (ha : Height.Table C.g (Matrix.of x.2.2.tab.1.1) a) :
    JTrace C j (Spine.digit G J M) ((given C J.pos r).repr x) := by
  refine JTrace.exit Spine.exitCode (JTrace.input (Spine.begin J.pos) x
    (Twin.Proofs.WLMI.Spine.begin C.link J.pos) (C.free rfl) ?_) rfl
  exact h.rounds L (Spine.store x.1 x.2.1 (Rapid.blank x.2.2)) (P:=x.2.1) hp ha
    ⟨rfl,Advance.refl _ _⟩

end WLMI.ThreadBits.SpineChecks
end
