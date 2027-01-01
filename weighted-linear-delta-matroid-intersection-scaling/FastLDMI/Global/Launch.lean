import FastLDMI.Global.Opening

/-! # High initial reconstruction and full-table coverage -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

variable {t m : ℕ} {cpu : Machine t m I K} {dsk : Runtime (Fin t) I K (Fin m)}
  {cell : State t m I K} {node : Frame t m I K}

open Numeric.Machine

variable [DecidableEq K]

namespace Covered
variable {k : Prices} (w : Covered cpu v k)
    {A₀ : Mat (Axes (Fin t) I) K} {b : I → ℤ}

include w

theorem enter_high {x : Frame t m I K} {z : Zone} {c d : ℕ}
    (s : Stored x.tree x.raw)
    (h : Numeric.Valid x.raw.raw.seed x.raw.raw.digits x.tree x.raw.label)
    (cl : Clear cpu.data.M x.raw) (height : (cache cpu v).height x ≤ (engine cpu).peak)
    (hi : z.high = true) (top : 128*cpu.data.M < x.raw.label.chart.live.card)
    (zone : zoneTask cpu x.raw.raw.mem.active z c)
    (read : calcOn (Panel.reset cpu.cfg.right x.raw.raw.mem)
      (display x.raw.label.reset x.raw.raw.mem.snap) d)
    (pay : c+d ≤ 20000*cpu.n^2) :
    ∃ out p, (engine cpu).call x .reset out p ∧
    (engine cpu).views.ok x.tree out ∧ (engine cpu).views.face out = ((engine cpu).face x).reset ∧
    (cache cpu v).active z ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧
      p + (cache cpu v).reserve z ⟨x.tree,out⟩ ≤ unitCost cpu v k*(engine cpu).n := by
  let y := x.raw.label.reset
  let U := x.raw.raw.mem.snap.tree
  let x₀ := display y x.raw.raw.mem.snap
  have b := ordinary_high s h cl top
  have z₀ := w.heightBound (x:=x) top height
  obtain ⟨G,C,j,rebuild,cost,tbl,ok⟩ := w.major.build h.reset s.actual.reset.exact b z₀ top (fun _ => rfl)
  let r := launch x.raw.raw z x₀ y.chart.mat G C
  have exposed : blank x₀ = display y (Panel.ordinary y U) :=
    blank_display s.actual.reset cl.clean
  have mount : Mounted x.raw.raw.seed x.raw.raw.digits y (blank x₀) := by
    rw [exposed]
    exact ⟨rfl,Panel.start s.actual.reset.exact h.reset b.ordinary⟩
  have e : Upper cpu (⟨r,y⟩ : State t m I K) :=
    ⟨exposed,⟨G,C,rfl,tbl,ok⟩,b.clipped,.inl (fun _ => rfl)⟩
  obtain ⟨_,_,_,_,_,budget⟩ := w.fixed
  let Z := restore cpu.cfg x.raw.raw.seed (blank x₀)
  have recov : Z.val = y.chart.mat := by
    unfold Z
    rw [exposed]
    exact recover_val budget (Panel.start s.actual.reset.exact h.reset b.ordinary)
      h.reset.origin.1 (fun _ _ => rfl)
  have run : command cpu x.tree x.raw.raw .reset r
      (c+1+(d+1+(2+(17+1+(Z.time+1+(8+1+j+1+1+35)))))) := by
    apply chain_of zone
    apply chain_of read
    apply branch_true hi
    exact rebuild_run (p:=cpu) (r:=x.raw.raw) (x:=x₀) recov rebuild z
  have st : Stored x.tree ⟨r,y⟩ := ⟨mount,h.reset.signs,s.ground.grid,s.ground.located⟩
  have act : Active cpu v z (⟨r,y⟩ : State t m I K) :=
    ⟨rfl,fun _ => e,by simp [hi]⟩
  refine ⟨_,_,graph x run rfl,st,rfl,act,le_rfl,?_⟩
  have paid := w.launch_bill pay (recover_le budget x.raw.raw.seed (blank x₀)) cost
    (charge_start (M:=cpu.data.M) (τ:=v.energy) w.axes w.dim.square z₀)
  simp only [cache,reserve,hi,if_true]
  exact paid

end Covered

end
end FastLDMI.Global
