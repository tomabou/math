import WLMI.Delay.Rapid

/-! # Distance, column price and priority updates on delayed storage -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}
variable (J : Kit K r n N h k l) {z : Desk K r n}
  {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)

def deskOpen (w : Wt n) (z : Desk K r n) :=
  renewDesk z (adjust H z.1.pair w z.1.X z.1.Y)

theorem opening (ho : Ordered D F w z.cfg) (hw : Grid w)
    (hc : Common D F R) (hr : R.card = r) (hf : 0 < defect z.1.pair) :
    let u := deskOpen H w z
    Start D F u.2 (dualR w u.2) (top r n) u.1.frame := by
  obtain ⟨δ,hg⟩ := adjust_ok H ho.closed.valid ho.feasible hw ho.gx ho.gy hc hr hf
  have hh : Raised z.cfg.tab (weight z.cfg.2 (dualR w z.cfg.2)) z.cfg.X z.cfg.Y
      (deskOpen H w z).1.X (deskOpen H w z).1.Y δ := by rw [dualR_weight]; exact hg
  have he := restart_ok ho.closed.valid ho.closed.good hh
  rw [dualR_weight] at he
  exact he

def beginCode : Cmd K (Input K r n N l) (Desk K r n) :=
  .seq (setupCode J.trees.pos J.trees.size).program
    (.seq (.pair (.atom .copy) (.seq (.atom .snd) (Half.search J.blue J.put)))
      (patchCode J).program)

def beginFee (n r h l k : ℕ) :=
  setupFee n r+10+Half.searchFee n r (Half.width r) h l k+resetFee n r h l
def beginRisk (n r N : ℕ) := Half.searchRisk n r N+n*(2*r)

theorem begin_ok (hz : Sparse.Honest z.1.1) (ho : Ordered D F w z.cfg)
    (hc : Common D F R) (hr : R.card = r) (hf : 0 < defect z.1.pair) :
    Likely (fun b : Bits N l =>
      let out := (beginCode J).run ((w,b),z)
      out.1 = deskOpen H w z ∧ out.2 ≤ beginFee n r h l k) (beginRisk n r N) := by
  let U := Half.factors z.1
  have hu : Half.Fits z.1.pair U := Half.factors_eq hz
  have hg : Half.Legal z.1.pair z.1.X z.1.Y z.2 (dualR w z.2) :=
    ⟨ho.closed.good.l,ho.closed.good.r⟩
  let xy := adjust H z.1.pair w z.1.X z.1.Y
  have ha := Half.search_ok J.blue J.put H J.cap hu ho.closed.valid hg hc hr hf
  rw [dualR_weight] at ha
  have hb := Half.renew_ok J.row hu.1 xy.1 z.2
  apply (ha.and hb).map
  rintro b ⟨⟨he,ht⟩,hr'⟩
  let g := setup ((w,b),z)
  have hu' : ((Half.search J.blue J.put).run g.2).1 = Option.some xy := he
  obtain ⟨h₁,h₂⟩ := (setupCode J.trees.pos J.trees.size).spec ((w,b),z)
  obtain ⟨h₃,h₄⟩ := (patchCode J).spec (g,Option.some xy)
  change ((setupCode J.trees.pos J.trees.size).program.run ((w,b),z)).1 = g at h₁
  simp only [beginCode,Cmd.run,Atom.ticks,addCost,h₁,hu',h₃]
  constructor
  · change rebuild z xy (Half.renew J.row b U.1 xy.1 z.2) = _
    rw [hr']; rfl
  · unfold beginFee
    change ((Half.search J.blue J.put).run g.2).2 ≤ _ at ht
    omega

end WLMI.Rapid
