import FastLDMI.Global.Engine

/-! # Common prices and the hypotheses on each component -/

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

structure Prices where
  step : ℕ
  high : ℕ
  highFactor : ℕ
  lowFactor : ℕ

def lowerCost (p : Driver T I K W) (v : Vouchers) :=
  Lower.fee p.n v.localFee p.base p.power p.rootFactor

def weightPrice (v : Vouchers) (k : Prices) :=
  100000 + 7100100*v.exchange + k.step + k.highFactor + k.lowFactor + meterRate v.cap v.energy

def unitCost (p : Driver T I K W) (v : Vouchers) (k : Prices) :=
  weightPrice v k * p.n * p.data.M

structure Covered (p : Machine t m I K) (v : Vouchers) (k : Prices) : Prop where
  dim : (engine p).Dimensions
  size : p.cfg.threshold = p.data.M
  tall : 2048*(quota p.n+1) ≤ v.cap
  fixed : Allow p.cfg p.n p.scale v.exchange
  widths : Motion.Widths p.motion p.data (List.finRange m) p.n p.scale k.step
  moves : Motion.Moves p.motion p.data (List.finRange m) p.n p.scale k.step
  preserves : Sprint.Preserves ⟨p.motion.high⟩ p.data (List.finRange m)
  major : Rack.Serves p.high (Fin m) p.data p.n v.cap v.energy k.high
  low : ∀ (B : HeapTree t m) (D : SiteGrid (Fin t) I (Fin m)),
    Lower.Spec p.cfg p.pricer p.n p.scale v.exchange v.localFee p.base p.power
      p.rootFactor (site (twice B) D)
  cheap : k.high ≤ k.highFactor*p.n*p.data.M
  cheapLow : lowerCost p v ≤ k.lowFactor*p.n*p.data.M

namespace Covered
variable {k : Prices} (w : Covered cpu v k)
include w

theorem det : Numeric.Deterministic (engine cpu).op :=
  engine_det w.major w.widths w.moves

theorem pos : 0 < cpu.n := w.dim.positive
theorem terminal : t ≤ cpu.n := w.dim.terms
theorem slots : cpu.cfg.left.len ≤ cpu.n := by
  rw [Axis.length_eq,Fintype.card_fin]
  exact w.terminal

theorem axes : Fintype.card (Axes (Fin t) I) ≤ cpu.n := by
  obtain ⟨_,_,_,_,_,g⟩ := w.fixed
  rw [← cpu.cfg.both.length_eq]
  have := g.size.large
  omega

theorem heightBound {x : Frame t m I K}
    (a : 128*cpu.data.M < x.raw.label.chart.live.card)
    (h : (cache cpu v).height x ≤ (engine cpu).peak) :
    Bounded cpu.data.M v.cap x.raw.raw.mem.snap.tree :=
  bounded a cpu.data.large w.dim.cover w.tall h

theorem rates (l : ℕ) :
    100000*cpu.n*l + 7100100*v.exchange*cpu.n*cpu.data.M*l +
      k.step*cpu.n*cpu.data.M*l + k.high*l + lowerCost cpu v*l +
      meterRate v.cap v.energy*cpu.n*cpu.data.M*l ≤ unitCost cpu v k*l := by
  have a := Nat.le_mul_of_pos_right (100000*cpu.n) cpu.data.large
  apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ a) _) _) (Nat.mul_le_mul_right _ w.cheap))
      (Nat.mul_le_mul_right _ w.cheapLow)) _)
  exact le_of_eq (by unfold unitCost weightPrice; ring)

theorem parts {l : ℕ} (s : 0 < l) :
    256+cpu.cfg.left.len*15 + k.step*cpu.n*cpu.data.M*l + k.high*l +
      lowerCost cpu v*l + meterRate v.cap v.energy*cpu.n*cpu.data.M*l ≤
      unitCost cpu v k*l := by
  have g := w.rates l
  have h := w.slots
  have n := w.pos
  have := Nat.le_mul_of_pos_right (100000*cpu.n) s
  omega

theorem quick {l : ℕ} (s : 0 < l) : 128 ≤ unitCost cpu v k*l := by
  have := w.parts s
  omega

theorem room : 0 < cpu.data.M := cpu.data.large

end Covered

end
end FastLDMI.Global
