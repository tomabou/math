import FastLDMI.Global.Output

/-! # Complete implementation of the digit interfaces -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral Pulse Tier.Emit

noncomputable section
set_option synthInstance.maxSize 1500


variable {K : Type} [Field K] [DecidableEq K] {m i N : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {S : Seed m i K} {b : Fin i → ℤ}
    {F : Finset (Fin i) → Prop} {g : ℤ}

namespace Covered
variable (w : Covered p v k)
include w

theorem capacity (h : 2*i+2 ≤ m) :
    Harvest.Code.Space p.cfg.both p.cfg.right m p.n (bits p.n) := by
  have a := w.axes
  simp only [Axes,Fintype.card_sum,Fintype.card_fin,width] at a
  exact ⟨by rw [Axis.length_eq]; exact w.axes,by simpa using h,
    by rw [Axis.length_eq,Fintype.card_fin]; omega,bits_cover _⟩

theorem supply (h : 0 < m) (u : 2*i+2 ≤ m) :
    (programs h p).Licensed (engine p) (cache p v) p.scale (weightPrice v k)
      (installCost p.n) (extractCost p.n) (readCost i) where
  det := Global.det h p
  engine := w.det
  dimensions := w.dim
  mount := by
    intro S b F g c ok
    let l := Scaling.Driver.reset p.n
    let x := blankState (ordinal m) p.cfg (Global.terminal h i) S l b
    have d : (ordinal m).len ≤ 2*p.n := by rw [ordinal_len]; exact w.dim.storage
    have r : p.cfg.both.len+1 ≤ p.n := by
      obtain ⟨_,_,_,_,_,s⟩ := w.fixed
      exact Tier.Maximum.small s
    have a := boot_le (ordinal m) p.cfg (Global.terminal h i) S l
      (Scaling.marked b fun _ => l) w.pos d r
    refine ⟨x,⟨_,⟨?_,rfl⟩,a⟩,rfl,seed_stored (ordinal m) p.cfg (Global.terminal h i) c ok,
      seed_clear (ordinal m) p.cfg (Global.terminal h i) S l b,
      seed_zero (ordinal m) p.cfg (Global.terminal h i) S l b,
      w.licensed S.mat b⟩
    exact congrArg (fun r => Labeled.mk r (S.face l (Scaling.marked b fun _ => l)))
      (boot_val (ordinal m) p.cfg (Global.terminal h i) S l b).symm
  forest := by
    intro A b y e c
    obtain ⟨s,t⟩ := engine_good e.normal.toGood
    have a : Clear p.data.M y.raw := c
    obtain ⟨L,f⟩ := (s.actual.finish a.clean t).forest
    obtain ⟨P,⟨j,run,bound⟩,proof⟩ := Harvest.Code.extract p.cfg.both p.cfg.right m
      (w.capacity u) t.origin.1 f
    refine ⟨P,⟨5+1+j+1,?_,?_⟩,proof⟩
    · exact ⟨j,run,rfl⟩
    unfold extractCost
    omega
  read := by
    intro A b y e c
    obtain ⟨s,t⟩ := engine_good e.normal.toGood
    have a : Clear p.data.M y.raw := c
    exact ⟨_,⟨_,Action.eval (fetchBits p y.raw.raw),read_le p y.raw.raw⟩,
      (read_val p y.raw.raw).trans (s.actual.origin a.clean).symm⟩

end Covered

end
end FastLDMI.Global
