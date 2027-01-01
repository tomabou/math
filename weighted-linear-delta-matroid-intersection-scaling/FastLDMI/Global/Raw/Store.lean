import FastLDMI.Global.Raw.Machine

/-! # The storage API takes and returns only physical pages -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {q : Bank m i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}


def storage (h : 0 < m) (p : Bank m i K) : StorageOps m i K (Page m i K) where
  mount x := Action.calcOn (boot (ordinal m) p.cfg (Global.terminal h i) x)
  forest x := Action.invoke (Harvest.Code.task p.cfg.both p.cfg.right m) (fetchStore x)
  read x := Action.calcOn (fetchBits p x)

theorem mounts (h : 0 < m) (p : Bank m i K) :
    Mounts (programs h p) (storage h p) (engine p) (machine p) Labeled.raw where
  ops := maps p
  mount r := ⟨congrArg Labeled.raw r.1,r.2⟩
  extract r := r
  read r := r

theorem determinate (h : 0 < m) (p : Bank m i K) :
    (storage h p).Determinate where
  mount := fun {x} => Action.unique_calc (boot (ordinal m) p.cfg (Global.terminal h i) x)
  forest := by
    intro x
    exact Action.unique_invoke (op:=Harvest.Code.task p.cfg.both p.cfg.right m)
      (Harvest.Code.deterministic p.cfg.both p.cfg.right m) (fetchStore x)
  read := fun {x} => Action.unique_calc (fetchBits p x)

abbrev routines (h : 0 < m) (p : Bank m i K) :=
  program (storage h p) (machine p) h

theorem fixed (w : Covered q v k) (h : 0 < m) : (routines h q).Deterministic :=
  ((determinate h q).functional (deterministic w) h).deterministic

end
end FastLDMI.Global.Raw
