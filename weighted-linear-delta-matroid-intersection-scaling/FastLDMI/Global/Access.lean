import FastLDMI.Global.Launch

/-! # Physical implementation of all licensed numerical commands -/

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

theorem license_reset {x} :
    (engine cpu).Normal x A₀ b → (cache cpu v).clear x → (cache cpu v).height x ≤ (engine cpu).peak → 0 < ((engine cpu).live x).card →
    ∃ out p, (engine cpu).call x .reset out p ∧
    (engine cpu).views.ok x.tree out ∧ (engine cpu).views.face out = ((engine cpu).face x).reset ∧
    (cache cpu v).active ((engine cpu).window x).zone ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧
      p + (cache cpu v).reserve ((engine cpu).window x).zone ⟨x.tree,out⟩ ≤ unitCost cpu v k*(engine cpu).n := by
  intro g c h pos
  obtain ⟨s,u⟩ := engine_good g.toGood
  have cl : Clear cpu.data.M x.raw := c
  obtain ⟨zone,hi,j,d,calcZone,read,pay⟩ := w.start_plan (x:=x) s
  let z := ((engine cpu).window x).zone
  by_cases top : z.high = true
  · exact w.enter_high (x:=x) s u cl h top (hi.mp top) calcZone read pay
  have low := Bool.eq_false_iff.mpr top
  have small : x.raw.label.chart.live.card ≤ 128*cpu.data.M :=
    Nat.le_of_not_lt (fun a => top (hi.mpr a))
  have n := clean_low cl small
  have n' := n
  rw [← w.size] at n'
  obtain ⟨e,_,_,_,act,cost⟩ := Lower.reset (w.low x.tree x.raw.raw.grid)
    s.actual u pos cl.clean n' zone low s.ground.located
  let y := x.raw.label.reset
  let r := cached x.raw.raw (display y x.raw.raw.mem.snap) z
  have st : Stored x.tree ⟨r,y⟩ :=
    ⟨⟨rfl,s.actual.reset⟩,u.reset.signs,s.ground.grid,s.ground.located⟩
  have on : Active cpu v z (⟨r,y⟩ : State t m I K) :=
    ⟨rfl,by simp [low],fun _ => ⟨act,small,n⟩⟩
  have run : command cpu x.tree x.raw.raw .reset r (j+1+(d+1+(2+17))) := by
    apply chain_of calcZone
    apply chain_of read
    apply branch_false low
    exact ⟨rfl,rfl⟩
  refine ⟨_,_,graph x run rfl,st,rfl,on,le_rfl,?_⟩
  have k₀ := (Nat.le_add_left _ _).trans cost
  change _ + reserve cpu v z (⟨r,y⟩ : State t m I K) ≤ _
  rw [reserve,if_neg top]
  exact w.start_bill pay k₀

theorem licensed (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) :
    (engine cpu).Access A b (cache cpu v) cpu.scale (unitCost cpu v k) where
  det := w.det
  reset := w.license_reset
  watch := w.license_watch
  release := w.license_release
  batch := w.license_batch
  consume := w.license_consume
  sizes := w.license_sizes
  prepare := w.license_prepare
  ask := w.license_ask
  raise := w.license_raise
  align := w.license_align
  individual := w.license_individual
  advance := w.license_advance
  maximum := w.license_maximum
  normalize := w.license_normalize

end Covered

end
end FastLDMI.Global
