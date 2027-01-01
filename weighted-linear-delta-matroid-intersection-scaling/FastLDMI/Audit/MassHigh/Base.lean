import FastLDMI.Audit.Price.Setting
import FastLDMI.Audit.MassHigh.Main

/-! # Keep the controller and its installation evidence at one public size

In particular the vouchers used below and the geometry of the pricer are
those of the same arithmetic family. A fresh existential choice of a
covered bank would not identify that family. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Global Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 2700
set_option maxRecDepth 3600
set_option maxHeartbeats 500000
variable {K : Type} [Field K] [DecidableEq K]
    {m i N D u n x y : ℕ} {data : Global.Label m i}
    {ε : ℝ}

open Global.Concrete Reduction.Physical

theorem controls (a : Arithmetic ε) (d : 0 < D) {z : Kit} {f : ScaleFees} (h : z.Valid f)
    (i : ℕ) {s : Margin.Settings} (c : Margin.Chosen (size i) D 300 s)
    (id : s = Global.parameters (size i) D) :
    let g := Global.shape i c
    let e := z K (rows i) i (size i) s.2.1 _ g
    let q := a.driver g D e
    a.scheduled g D s e = q ∧ (∃ k, Global.Covered q (a.vouchers f (size i) s.1) k) ∧
      ∃ t, Rate q.data.M q.cut q.scale t := by
  let g := Global.shape i c
  let e := z K (rows i) i (size i) s.2.1 _ g
  have loaded : Global.Installed e f _ (size i) s.2.1 := h K (rows i) i (size i) s.2.1 _ g
  obtain ⟨u,t⟩ := Arithmetic.control (Global.positive i) d
  rw [←id] at u t
  obtain ⟨j,p⟩ := a.cover (D:=D) g loaded u
  have eq : a.scheduled g D s e = a.driver g D e :=
    (congrArg (fun y => a.scheduled g D y e) id).trans (a.schedule g d e)
  dsimp only
  refine ⟨eq,⟨_,p⟩,slack D (size i),?_⟩
  dsimp only [Arithmetic.driver,Global.Driver.cut]
  exact t

theorem original_page (s : Spiral.System) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) :
    let i := labels n x y
    let r := (prepareDims s.degree n x y).out
    let h := Global.shape i (prepareDims_chosen s.positive n x y)
    let e := s.program.equipment K (rows i) i (size i) r.2.1 _ h
    let q := s.plan.q.driver h s.degree e
    let f := Spiral.fees s.bounds s.threshold
    let v := s.plan.q.vouchers f (size i) r.1
    s.program.pages K n x y = Price.seat n x y q ∧ Price.Appropriate n x y q ∧
      ∃ k : Global.Prices, Global.Covered q v k := by
  let i := labels n x y
  let r := (prepareDims s.degree n x y).out
  let h := Global.shape i (prepareDims_chosen s.positive n x y)
  let e := s.program.equipment K (rows i) i (size i) r.2.1 _ h
  obtain ⟨typed,⟨k,cov⟩,w⟩ := controls (K:=K) s.plan.q s.positive
    (Spiral.kit_valid s.bounds s.positive s.sufficient) i (prepareDims_chosen s.positive n x y) rfl
  have eq : s.program.pages K n x y =
      Price.seat n x y (s.plan.q.scheduled h s.degree r e) := rfl
  exact ⟨eq.trans (congrArg (Price.seat n x y) typed),⟨rfl,⟨_,_,cov⟩,w⟩,_,cov⟩

/-- Both motion commands belong to the same recursively chosen hardware. -/
theorem active_motion (s : Spiral.System) (h : Global.Geometry m i N u data) :
    let e := s.program.equipment K m i N u data h
    e.lower = Gliding.Convoy.program s.plan.q.kernels K m i N u data h ∧
      e.unit = unitMotion s.plan.q.kernels h := by
  change (Spiral.build s.bounds s.positive s.sufficient K N m i u data h).1.lower = _ ∧
    (Spiral.build s.bounds s.positive s.sufficient K N m i u data h).1.unit = _
  rw [Spiral.build,Nat.strongRecOn_eq]
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Audit.Mass
