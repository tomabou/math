import FastLDMI.Global.Logger.Preserve

/-! # Recovering the gauge used by exactly the same canopy export -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a b c d : ℝ} {G : MM.Kernels}

open Pulse Harvest.Code Unroll
variable {x : Slot (rows i) i K} {z : Canopy (Fin (rows i)) (Fin i) K}
    {y : TS2.Recursive.Face i K} {B : ChartMat i K} {γ : ℕ}
    {s : Store (Space i) K} {j : ℕ} {e : Fin j → Unroll.Event (Space i) K}
    {U : Finset (Space i)} 


def dump (p : Bank (rows i) i K) (x : Slot (rows i) i K) := do
  let tree ← fetchStore x.raw
  let u ← unroll p.cfg.both tree
  let first ← Pulse.fst u
  gauge p.cfg.right first

def addition (n : ℕ) := 1000*(n+1)^2

theorem dump_time (w : Covered p v k) (a : Alt y.chart.mat)
    (u : Ordinary y x.raw.mem.snap.tree) : (dump p x).time ≤ addition p.n := by
  obtain ⟨L,b⟩ := u.forest
  have e := nilPivot (P:=plant y.chart) a x.raw.mem.snap.tree.q
  obtain ⟨_,_,q⟩ := Unroll.verified p.cfg.both e b
  have m := w.capacity (show 2*i+2 ≤ rows i by rfl)
  have n := m.fits
  have r := m.axis
  have d := gauge_le p.cfg.right (unroll p.cfg.both x.raw.mem.snap.tree).val.1
  change 5+1+((unroll p.cfg.both x.raw.mem.snap.tree).time+1+
    (2+1+(gauge p.cfg.right (unroll p.cfg.both x.raw.mem.snap.tree).val.1).time)) ≤ _
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right q 1)
    (Nat.add_le_add_left d _)) _)
  have q₀ : (p.cfg.both.len + 1)^2 ≤ (p.n+1)^2 := by gcongr
  have r₀ : (p.cfg.right.len+1)^2 ≤ (p.n+1)^2 := by gcongr; omega
  unfold addition
  have r₁ : 1 ≤ (p.n+1)^2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem release_link (w : Covered p v k) (a : Alt y.chart.mat)
    (o : Unroll.Path (plant y.chart) U e) (m : o.x j = stripe s)
    (u : Forest (plant y.chart) All s (o.L j))
    (out : (Harvest.Code.release p.cfg.both p.cfg.right e (o.x 0) s (rows i)).val = some z) :
    Link y (gauge p.cfg.right (o.x 0)).val z := by
  have c := Harvest.closed (w:=o) a u m
  have l : j+2 ≤ rows i := (Nat.add_le_add_right (o.length m u) _).trans
    (w.capacity (show 2*i+2 ≤ rows i by rfl)).extra
  refine ⟨_,_,_,o,Harvest.Slot.ofBound l,s.B,c,?_,gauge_val _ o⟩
  apply Option.some.inj
  rw [← out]
  unfold Harvest.Code.release
  refine (branch_yes l).1.trans ?_
  simp only [bind_val,ref_val,numbering_val]
  have g : Harvest.paint o = s.q := by rw [Harvest.paint,m];rfl
  rw [← g,expand_val]

end
end FastLDMI.Global.Logger
