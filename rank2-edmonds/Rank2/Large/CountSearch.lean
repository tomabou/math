import Rank2.Large.Units

/-! Bounds on one forward search, including all repeats and the
complete reconstruction of the first failed probe. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Trial
open Matrix Module Run Code Scheme Polynomial

variable {d m s q c r f a n w k t N : ℕ} {I J C U B T : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U] [Fintype B] [Fintype T] [Online.Address T]
  {P : Program d m s q c I J C U B} {u : LevelKernels d m a s T}

structure SmallScale (r : ℕ) (u : LevelKernels d m a s T) : Prop where
  one : 1 ≤ r
  m : Mono r m 1 3200
  a : Mono r a 3 16
  tests : Mono r u.r 1 1
  compact : Mono r u.n 1 17
  product : Mono r u.w 1 41
  external : Mono r u.wide 1 2479
  ambient : Mono r u.N 1 3201
  thin : Mono r u.t 1 6404

namespace SmallScale
open Rank2.Large.Trial.Units
omit [Online.Address T] in
theorem tester (h : SmallScale r u) : Mono r (Tester.cost u.r u.n u.wide) 117 2513 :=
  by
    have h₁ := Units.tester h.one h.tests h.compact h.external
    norm_num at h₁
    exact h₁

omit [Online.Address T] in
theorem review (h : SmallScale r u) (hf : Mono r f 7 2896) :
    Mono r (Review.cost u.r u.n u.wide f u.w) 228 2930 :=
  (h.tester.sum (detect h.one hf h.compact h.compact) h.one).sum (h.product.scale 6) h.one

omit [Online.Address T] in
theorem read (h : SmallScale r u) (hf : Mono r f 7 2896) :
    Mono r (Site.readCost f u.n u.wide) 100 2913 := by
  have c := Mono.const r
  have h₀ := ((h.compact.mul h.compact).scale 6).sum
    (h.compact.mul ((h.external.times 9).sum (c 1) h.one)) h.one
  exact h₀.sum
    ((mat h.one hf h.compact (c 4)).sum
      ((mat h.one h.compact h.compact (c 4)).sum
        (mat h.one h.compact h.external ((h.compact.times 10).sum (c 6) h.one)) h.one)
      h.one) h.one

omit [Online.Address T] in
theorem request (h : SmallScale r u) (hf : Mono r f 7 2896) (ht : Mono r t 1 739) :
    Mono r (Site.requestCost u f t) 347 2930 := by
  have c := Mono.const r
  have r₁ := h.read hf
  have r₂ : Mono r (u.groupCost f t) 247 2930 :=
    ((h.review hf).sum (c 3) h.one).sum ((h.product.scale 12).sum (ht.times 4) h.one) h.one
  exact r₁.sum r₂ h.one

omit [Online.Address T] in
theorem align (h : SmallScale r u) : Mono r (Site.alignmentCost m u.w) 86 3241 := by
  exact ((((h.m.times 2).times 6).sum (h.m.mul (h.product.scale 16)) h.one).sum
    ((h.m.times 2).times 7) h.one).sum
    ((h.m.times 2).times 22) h.one

omit [Online.Address T] in
theorem upload (h : SmallScale r u) : Mono r (Site.uploadCost m a) 32 3216 :=
  h.m.mul ((h.a.times 6).sum (Mono.const r 14) h.one)

omit [Online.Address T] in
theorem issue (h : SmallScale r u) (hw : Mono r w 1 5578) :
    Mono r (Site.issuePrice u w) 174 5578 :=
  ((h.align.sum (hw.scale 50) h.one).sum h.upload h.one).sum (h.m.times 6) h.one

omit [Online.Address T] in
theorem block (h : SmallScale r u) (hw : Mono r w 1 5578)
    (hf : Mono r f 7 2896) (ht : Mono r t 1 739) (hk : Mono r k 1 2461) :
    Mono r (Site.blockCost u w k f t) 521 5578 :=
  (h.issue hw).sum (hk.mul (h.request hf ht)) h.one

omit [Online.Address T] in
theorem step (h : SmallScale r u) (hw : Mono r w 1 5578) :
    Mono r (Site.stepWork u w) 194 5578 := by
  have c := Mono.const r
  have hs : Mono r (Reporter.work u.r u.n u.w u.wide) 155 2513 :=
    ((h.tester.sum (detect h.one (c 1) h.compact h.compact) h.one).sum
      (h.product.scale 8) h.one).sum (detect h.one (c 1) h.compact h.external) h.one
  exact hs.sum ((hw.scale 25).sum (mat h.one (c 1) (h.m.times 2) (c 4)) h.one) h.one

omit [Online.Address T] in
theorem retry (h : SmallScale r u) (hw : Mono r w 1 5578) (hf : Mono r f 7 2896) :
    Mono r (Site.retryWork u w f) 476 5578 := by
  have c := Mono.const r
  have r₁ := h.read hf
  have hh := ((mat h.one (c 1) h.compact (c 4)).sum (hw.scale 50) h.one).sum r₁ h.one
  have hr : Mono r (Site.rebuildCost u w f) 196 5578 :=
    (hh.sum ((h.compact.mul h.compact).scale 6) h.one).sum h.upload h.one
  exact (h.align.sum hr h.one).sum (h.step hw) h.one

omit [Online.Address T] in
theorem level (h : SmallScale r u) (hr : 2000 ≤ r) (hw : Mono r w 1 5578)
    (hf : Mono r f 7 2896) (ht : Mono r t 1 739) (hk : Mono r k 1 2461) :
    Mono r (Site.perLevel u w k f t) 800 6317 := by
  have hl := (mat h.one (Mono.const r 1) (h.m.times 2) (Mono.const r 4)).sum
    (h.retry hw hf) h.one
  have hv : Mono r (Site.perLevel u w k f t) 522 6317 := by
    unfold Site.perLevel
    rw [add_assoc]
    exact (ht.mul (h.block hw hf ht hk)).sum (Mono.one
      (hl.shift ((by decide : 490 ≤ 2000).trans hr))) h.one
  exact le_trans hv (Nat.mul_le_mul_right _ (by decide))

theorem search (h : SmallScale r u) (hr' : 2000 ≤ r) (hw : Mono r w 1 5578)
    (hf : Mono r f 7 2896) (ht : Mono r t 1 739) (hk : Mono r k 1 2461) (hq : Mono r q 1 16) :
    Mono r (Site.searchCost u w k f t q) 1615 6333 := by
  have c := Mono.const r
  have hr : Mono r (Site.price a q) 34 32 :=
    (hq.mul (((h.a.times 10).sum (c 1) h.one).sum (c 2) h.one)).sum (c 1) h.one
  have hh := Mono.one ((h.m.mul (hr.sum (c 2) h.one)).shift
    ((by decide : 36 ≤ 2000).trans hr'))
  have hx := ((hq.sum (c 1) h.one).mul (h.level hr' hw hf ht hk)).sum hh h.one
  exact le_trans hx (Nat.mul_le_mul_right _ (by decide))

end SmallScale
end Rank2.Large.Trial
