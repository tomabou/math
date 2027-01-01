import FastLDMI.Audit.Price.Guarded

/-! # Aligning one concrete digit with its canonical history -/

namespace FastLDMI.Audit.Price
open LDMI Finset Numeric Numeric.Entry Numeric.Dispatch CallTree Global
open History
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {K : Type} [Field K] [DecidableEq K] {m i t W : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {h : 0 < m} {j : Page p} {l : List (Page p)} {A : Dual.Instance i K}
    {a : Scaling.Arg (Dual.Instance i K) i}
    {y old : Dual.Result m i (Global.Slot m i K)}
open Scaling Scaling.Driver
variable {u z z' : StageAt m i K} {t' : ℕ}
    (bank : Covered p v k)
include bank

theorem boot_pair (g : Dual.startTask (tagged h A j) a z t)
    (r : Dual.startTask (locked h p) a z' t') :
    z = z' ∧ Matches h (.first (argument z.1)) j := by
  obtain ⟨_,_,_,s,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,x,rfl⟩,rfl,rfl⟩,rfl⟩ := g
  obtain ⟨_,_,_,m,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,y,rfl⟩,rfl,rfl⟩,rfl⟩ := r
  have f : Task.Deterministic (Task.seq (prep (Dual.Instance i K) i)
      (Scaling.Driver.place (Dual.Instance i K) i)) := by
    apply Task.Deterministic.seq
    · exact Shield.prep_det
    exact Shield.place_det
  obtain ⟨rfl,_⟩ := f s m
  have b := ((Global.det h p).functional bank.det h).deterministic
  refine ⟨?_,matches_first bank x y⟩
  have w := (Raw.original (programs h p) (engine p)).first y
  have eq := (b.1 ((untag j).1.map x) w).1
  exact Prod.ext rfl eq

theorem advance_pair (g : advance (tagged h A j) u z t)
    (r : advance (locked h p) u z' t') :
    z = z' ∧ Matches h (.next (nextArg (advanceStage (lowerStage Labeled.raw u)))) j := by
  rcases g with ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,x,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  rcases r with ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,y,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  have b := ((Global.det h p).functional bank.det h).deterministic
  refine ⟨?_,matches_next bank x y⟩
  have w := (Raw.original (programs h p) (engine p)).next y
  have eq := (b.2 ((untag j).2.map x) w).1
  exact Prod.ext rfl eq

end FastLDMI.Audit.Price
