import FastLDMI.Global.Release

/-! # Initial tags, clearing observations and the shared setup time -/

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

theorem start_plan {x : Frame t m I K} (s : Stored x.tree x.raw) :
    let z := ((engine cpu).window x).zone
    z = Lower.startZone cpu.cfg cpu.n cpu.scale cpu.base cpu.rootFactor
      x.raw.label.chart.live.card ∧
    (z.high = true ↔ 128*cpu.data.M < x.raw.label.chart.live.card) ∧
    ∃ c d, zoneTask cpu x.raw.raw.mem.active z c ∧
      calcOn (Panel.reset cpu.cfg.right x.raw.raw.mem)
        (display x.raw.label.reset x.raw.raw.mem.snap) d ∧ c+d ≤ 20000*cpu.n^2 := by
  have u : ((engine cpu).window x).zone = Zone.make cpu.n cpu.data.M cpu.cut
      x.raw.label.chart.live.card := by
    rw [Engine.window_eq _ _ w.terminal]; rfl
  obtain ⟨c,a,e⟩ := zone_cost cpu x.raw.raw.mem.active w.terminal w.pos
  have q := Panel.reset_time cpu.cfg.right x.raw.raw.mem
  have h : cpu.cfg.right.len ≤ cpu.n := by
    rw [Axis.length_eq]
    exact w.dim.pairs
  have n := w.pos
  have r := Nat.le_self_pow (by decide : 2 ≠ 0) cpu.n
  dsimp only
  rw [u]
  refine ⟨by rw [Lower.startZone,w.size]; rfl,by simp [Zone.high,Zone.make],
    c,_,?_,⟨?_,rfl⟩,by omega⟩
  · rw [s.live]
    rw [s.live] at a
    exact a
  · exact (congrArg (fun x => (Panel.reset cpu.cfg.right x).val) s.mounted.1).symm

theorem launch_bill {c d r j e b₀ : ℕ}
    (p : c+d ≤ 20000*cpu.n^2)
    (q : r ≤ 40*v.exchange*cpu.n^2*cpu.cfg.threshold)
    (a : j+b₀ ≤ k.high*cpu.n)
    (z : e ≤ meterRate v.cap v.energy*cpu.n*cpu.data.M*cpu.n) :
    16+(c+1+(d+1+(2+(17+1+(r+1+(8+1+j+1+1+35))))))+(e+b₀) ≤ unitCost cpu v k*cpu.n := by
  have b := w.rates cpu.n
  have h : 0 < cpu.n*cpu.n := Nat.mul_pos w.pos w.pos
  rw [w.size,show 40*v.exchange*cpu.n^2*cpu.data.M =
    40*v.exchange*cpu.n*cpu.data.M*cpu.n by ring] at q
  rw [Nat.pow_two] at p
  simp only [Nat.mul_assoc] at q a z b
  omega

theorem start_bill {c d e : ℕ} (p : c+d ≤ 20000*cpu.n^2)
    (q : e ≤ lowerCost cpu v*cpu.n) :
    16+(c+1+(d+1+(2+17)))+e ≤ unitCost cpu v k*cpu.n := by
  have b := w.rates cpu.n
  have h : 0 < cpu.n*cpu.n := Nat.mul_pos w.pos w.pos
  rw [Nat.pow_two] at p
  rw [Nat.mul_assoc 100000] at b
  omega

omit w in
theorem clean_low (a : Clear M s) (l : s.label.chart.live.card ≤ 128*M) :
    Tier.Normal M s.raw.mem.snap.bank All s.raw.mem.snap.tree := by
  have e := a.normal
  rw [limitRows,if_neg (not_lt.mpr l)] at e
  exact Lower.transport e (fun _ _ => rfl) a.clean (.inl le_rfl)

omit w in
theorem ordinary_high (a : Stored B s) (h : Numeric.Valid s.raw.seed s.raw.digits B s.label)
    (c : Clear M s) (t : 128*M < s.label.chart.live.card) :
    Base B s.raw.grid s.label.reset s.raw.mem.snap.tree := by
  have e := c.normal
  rw [limitRows,if_pos t] at e
  exact ⟨a.actual.reset.finish c.clean h.reset,e,a.ground.grid,a.ground.located⟩

end Covered

end
end FastLDMI.Global
