import FastLDMI.Global.Logger.Inspect

/-! # Consistency of the additional output with the original release -/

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


theorem dump_link (w : Covered p v k) (a : Alt y.chart.mat)
    (u : Ordinary y x.raw.mem.snap.tree)
    (out : extractTask p x z γ) :
    Link y (dump p x).val z := by
  let s := x.raw.mem.snap.tree
  obtain ⟨L,b⟩ := u.forest
  have e := nilPivot (P:=plant y.chart) a s.q
  obtain ⟨⟨M,q⟩,_,_⟩ := Unroll.verified p.cfg.both e b
  obtain ⟨o,v',_,m,t⟩ := q.path
  rw [← t] at b
  obtain ⟨_,⟨d,_⟩,_⟩ := out
  change (Harvest.Code.run p.cfg.both p.cfg.right (rows i) s).val = some z at d
  simp only [Harvest.Code.run,bind_val,issue,Pulse.fst,Pulse.snd,vector_val] at d
  change Link y (gauge p.cfg.right (unroll p.cfg.both s).val.1).val z
  rw [← v']
  exact release_link w a o m b (by rw [v'];exact d)

end
end FastLDMI.Global.Logger
