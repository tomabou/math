import WLMI.ThreadBits.SpineBefore

/-! # One opening followed by one phase, with the same panel -/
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

structure Paid (C : Machine K) (G : Three.Gear n N h k) (J : Kit K n h)
    (M : Motor K n r h l) (p a b j : ℕ) : Prop where
  hm : Mirror C J
  hs : Sound J
  motor : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j
  portal : PortalCost C G l (partFee C p (Pending.cellsFee C n a b)) j

theorem carry {X Y : Type} (p : Jet K X Y) (x : X) (v : p.carry.Space) :
    (Height.Flow.out p.carry x v).1 = x := rfl

theorem link {X Y Z : Type} (p : Jet K X Y) (q : Jet K Y Z) (x : X)
    (R : Z → Prop) (hr : ∀ v : p.Space, ∀ u : q.Space, R (Height.Flow.out q
      (Height.Flow.out p x v) u)) (w : (p.link q).Space) : R (Height.Flow.out (p.link q) x w) :=
  hr w.1 w.2

theorem Paid.turn (h : Paid C G J M p a b j) (L : Laws C)
    (x : Data K n r) (hp : Height.Table C.g (Matrix.of P.2) p) (ha : Height.Table C.g A a)
    (hx : Seen A P x c) (hc : c+Spine.steps n ≤ b) :
    JTrace C j (Spine.turn G J M) ((data C n r ⟨0,J.pos⟩).repr x) ∧
    ∀ v : (Spine.turn G J M).Space,
      Seen A P (Height.Flow.out (Spine.turn G J M) x v) (c+Spine.steps n) := by
  have hz := Pending.valid (C:=C) (outer_pos _) (inner_pos _) ha
    (InFrame.mono hx.2 (show c ≤ b by omega))
  have hv := before L J x hz.joint h.motor.le (show Height.Table C.g (Matrix.of x.2.1.2) p by
    rw [hx.1]; exact hp) h.portal
  have ha' (v : (Spine.before G J r l).Space) :=
    h.hs.after L h.hm h.motor (Height.Flow.out (Spine.before G J r l) x v) ha
      (show Seen A P _ c from hx) hc
  exact ⟨JTrace.link L (Twin.Proofs.WLMI.Spine.before C.link G J J h.hm r l) hv
    (fun v => (ha' v).1), link (Spine.before G J r l) (Spine.after J M) x
      (fun z => Seen A P z (c+Spine.steps n)) (fun v => (ha' v).2)⟩

end WLMI.ThreadBits.SpineChecks
end
