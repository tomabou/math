import Rank2.Large.CountSearch

/-! The large trial fits the time budget r^8768 at the fine scale
where one full dimension is at most r^3200. All constants are
retained, including simultaneous materialisations at all levels. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Trial
open Matrix Module Run Code Scheme Polynomial

variable {d m s q c r f a n w k t N : ℕ} {I J C U B T : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Fintype C] [Fintype U] [Online.Address U] [Fintype B] [Fintype T]
  {P : Program d m s q c I J C U B} {u : LevelKernels d m a s T}

structure Scaled (r : ℕ) (P : Program d m s q c I J C U B) : Prop where
  scale : SmallScale r P.kernels
  keys : Mono r (Fintype.card U) 1 2880
  blocks : Mono r (Fintype.card B) 1 739
  cache : s = r^1592
  levels : Mono r q 1 16
  panels : Mono r c 1 321
  k : Mono r P.k 1 2461
  steps : Mono r P.steps 1 2432
  gap : Mono r P.gap 2 3184
  l : Mono r P.l 1 320
  w : Mono r P.w 1 5578
  W : Mono r P.W 1 7205
  n : Mono r P.n 1 2478
  z : Mono r P.z 1 33

namespace Scaled
open Rank2.Large.Trial.Units

omit [Online.Address I] [Online.Address U] in
theorem slots (h : Scaled r P) : Mono r (Fintype.card (Line m)) 2 3200 := by
  rw [line_size]
  exact h.scale.m.times 2

omit [Online.Address I] [Online.Address U] in
theorem colours (h : Scaled r P) : Mono r (Fintype.card (C × Bool)) 6 16 := by
  rw [Fintype.card_prod,Fintype.card_bool]
  exact h.scale.a.times 2

omit [Online.Address I] [Online.Address U] in
theorem width (h : Scaled r P) : Mono r (Fintype.card (Measure.Width C U)) 7 2896 := by
  rw [Fintype.card_sum,Fintype.card_prod]
  exact (h.colours.mul h.keys).sum h.keys h.scale.one

omit [Online.Address I] [Online.Address U] in
theorem maximum (h : Scaled r P) : Mono r P.maximum 6 2464 :=
  (h.steps.mul (h.levels.mul h.scale.a)).times 2

omit [Online.Address I] [Online.Address U] in
theorem rate (h : Scaled r P) : Mono r P.rate 254 3184 := by
  have h₁ := h.scale.one
  have hl : Mono r P.lost 108 2816 :=
    ((h.scale.a.times 2).mul (h.maximum.mul h.l)).mul h.scale.a
  exact ((h.gap.sum (h.maximum.scale 5) h₁).sum (h.panels.mul h.maximum) h₁).sum (hl.times 2) h₁

omit [Online.Address I] [Online.Address U] in
theorem cache_width (h : Scaled r P) : Mono r s 1 1592 := Mono.one h.cache.le

omit [Online.Address I] [Online.Address U] in
theorem point (h : Scaled r P) (hr : 2000 ≤ r) : Mono r (pointCost P) 500 5578 := by
  have h₁ := h.scale.one
  have c := Mono.const r
  have h₂ : Mono r (Site.payloadWork P.z P.w P.kernels.N s
      (Fintype.card (Measure.Width C U))) 106 5578 :=
    ((mat h₁ h.width h.z (c 4)).sum (h.w.scale 30) h₁).sum
      (mat h₁ h.z h.scale.ambient (buffered h₁ h.cache_width)) h₁
  have h₃ : Mono r (Contact.prepWork P.n P.w) 168 5578 :=
    ((((h.n.times 3).sum (c 2) h₁).sum (h.w.scale 49) h₁).sum (c 2) h₁).scale 3
  have ht := tester h₁ h.scale.tests h.z h.scale.ambient
  norm_num at ht
  have h₄ : Mono r (Contact.work P.z P.n P.w P.kernels.r
      (Fintype.card (Measure.Width C U)) P.kernels.N) 391 5578 :=
    (ht.sum (detect h₁ h.width h.z h.z) h₁).sum
      (h₃.add h.w) h₁
  have hc : Mono r (Position.setCost P.z) 26 66 :=
    ((h.z.mul h.z).scale 22).sum (h.z.times 4) h₁
  have hp : Mono r (pointCost P) 498 5578 :=
    (h₂.add h₄).sum (Mono.one (hc.shift ((by decide : 26 ≤ 2000).trans hr))) h₁
  exact le_trans hp (Nat.mul_le_mul_right _ (by decide))

omit [Online.Address U] in
theorem inspect (h : Scaled r P) (hr : 2000 ≤ r) : Mono r (inspectCost P) 2270 6333 := by
  have h₁ := h.scale.one
  have h₂ : Mono r P.observeCost 147 6096 :=
    (mat h₁ h.width h.slots (Mono.const r 6)).sum (h.w.scale 21) h₁
  have h₃ := h.scale.search hr h.w h.width h.blocks h.k h.levels
  have hm := Mono.one ((h.scale.m.times 26).shift ((by decide : 26 ≤ 2000).trans hr))
  exact le_trans ((h₂.sum h₃ h₁).sum (hm.sum (h.point hr) h₁) h₁)
    (Nat.mul_le_mul_right _ (by decide))

omit [Online.Address I] [Online.Address U] in
theorem guide (h : Scaled r P) (hr : 2000 ≤ r) :
    Mono r (Zones.guideW (Fin m) (Line m) C U 0) 660 6112 := by
  have hm : m ≤ r^3200 := by simpa [Mono] using h.scale.m
  have hu : Fintype.card U ≤ r^2880 := by simpa [Mono] using h.keys
  have h' := Zones.guide_bound h.scale.one hr ((Fintype.card_fin _).le.trans hm)
    h.slots h.scale.a hu 0
  rw [zero_mul,add_zero] at h'
  exact h'

omit [Online.Address I] in
theorem check (h : Scaled r P) (hr : 2000 ≤ r) : Mono r P.checkCost 692 6112 := by
  have h₁ := h.scale.one
  have h₂ : Mono r (Chunks.update U (Line m) 0) 1 3201 := by
    rw [Chunks.update,zero_mul,add_zero]
    exact Mono.one ((h.slots.times 22).shift ((by decide : 44 ≤ 2000).trans hr))
  have h₃ := Mono.one ((h.scale.ambient.scale 22).shift ((by decide : 22 ≤ 2000).trans hr))
  exact le_trans (((h₃.add h₃).sum (h.guide hr) h₁).sum h₂ h₁)
    (Nat.mul_le_mul_right _ (by decide))

omit [Online.Address I] [Online.Address U] in
theorem roll (h : Scaled r P) (hr : 2000 ≤ r) : Mono r P.rollCost 15 3957 := by
  have h₁ := h.scale.one
  have h₂ := h.blocks.mul ((h.scale.ambient.scale 22).sum (Mono.const r 4) h₁)
  have h₃ : Mono r P.dictionaryCost 52 3956 := h₂.sum (h.levels.mul h₂) h₁
  have h₄ : Mono r (Request.total P) 77 3956 :=
    h.blocks.mul ((h.scale.ambient.mul ((h.scale.a.times 8).sum (Mono.const r 52) h₁)).sum
      (Mono.const r 1) h₁)
  have h₅ : Mono r P.rollCost 206 3956 := h₄.add (h₄.add h₃)
  exact (h₅.shift ((by decide : 206 ≤ 2000).trans hr)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem next (h : Scaled r P) (hr : 2000 ≤ r) : Mono r (nextCost P+6) 2983 6333 :=
  ((h.inspect hr).sum ((h.check hr).sum (h.roll hr) h.scale.one) h.scale.one).sum
    (Mono.const r 6) h.scale.one

omit [Online.Address I] [Online.Address U] in
theorem moves (h : Scaled r P) : Mono r P.oneMove 551 6096 := by
  have h₁ := h.scale.one
  have h₂ := direct h₁ h.cache_width h.scale.ambient
  have h₃ := dense h₁ h.keys h.slots
  exact ((h₂.add h₂).sum (h.colours.mul h₃) h₁).sum h₃ h₁

omit [Online.Address I] [Online.Address U] in
theorem control (h : Scaled r P) : Mono r P.controlCap 3412 8560 := by
  have h₁ := h.scale.one
  have h₂ : Mono r (P.kernels.N/s) 1 1609 := by
    have e : Mono r (P.kernels.N/r^1592) 1 1609 := h.scale.ambient.quot h₁
    exact e.from_le (Nat.div_le_div_left h.cache.ge (Nat.pow_pos h₁))
  have h₃ := h₂.mul (materialize h₁ h.scale.ambient h.scale.thin)
  exact ((h.maximum.mul h.moves).sum h₃ h₁).sum h₃ h₁

omit [Online.Address I] [Online.Address U] in
theorem history (h : Scaled r P) : Mono r P.historyCap 664 8768 := by
  have h₁ := h.scale.one
  have hb {a v : ℕ} (ha : Mono r a 6 16) (hv : Mono r v 4 0) :
      Mono r (Bank.cap P.kernels.N s P.kernels.t a v) 332 8013 := by
    have e := Units.cap h₁ h.scale.ambient h.scale.thin ha hv
    exact (congrArg (fun t => Mono r (Bank.cap P.kernels.N t P.kernels.t a v) 332 8013)
      h.cache).mpr e
  have h₂ := hb (a := 0) (v := 0) (Nat.zero_le _) (Nat.zero_le _)
  have h₃ := hb (h.scale.a.times 2) (Mono.const r 4)
  exact (h.blocks.mul h₂).sum (h.levels.mul (h.blocks.mul h₃)) h₁

omit [Online.Address I] [Online.Address U] in
theorem prepare (h : Scaled r P) : Mono r (prepareCost P) 55 6402 :=
  (h.scale.m.times 3).sum ((h.scale.ambient.mul h.scale.ambient).scale 52) h.scale.one

omit [Online.Address I] [Online.Address U] in
theorem initial (h : Scaled r P) (hr : 2000 ≤ r) : Mono r P.beginCost 768 7221 := by
  have h₁ := h.scale.one
  have h₂ := (h.scale.ambient.mul h.scale.ambient).scale 26
  have c := Mono.const r
  have hp : Mono r P.bucketCost 54 7221 :=
    ((h.scale.a.times 2).mul ((h.W.scale 5).sum (c 2) h₁)).sum
      ((mat h₁ h.keys h.slots (c 1)).sum (h.keys.times 4) h₁) h₁
  have h₃ : Mono r P.bucketCost 56 7221 := le_trans hp (Nat.mul_le_mul_right _ (by decide))
  exact ((h₂.add h₂).sum h₃ h₁).sum (h.guide hr) h₁

omit [Online.Address I] [Online.Address U] in
theorem blank (h : Scaled r P) : Mono r P.blankCost 71 6402 := by
  have h₁ := h.scale.one
  have h₂ := h.scale.ambient.mul h.scale.ambient
  have h₃ := h.blocks.times 2
  have h₄ := ((h₂.scale 39).sum h₃ h₁).sum (h.levels.sum (Mono.const r 1) h₁) h₁
  exact ((h₂.scale 26).sum h₃ h₁).add h₄

omit [Online.Address I] [Online.Address U] in
theorem build (h : Scaled r P) (hr : 2000 ≤ r) : Mono r (buildCost P) 1582 8768 := by
  have h₁ := h.scale.one
  have hb := h.prepare.sum ((h.initial hr).sum (h.blank.sum ((h.roll hr).sum h.history h₁) h₁) h₁) h₁
  exact le_trans hb (Nat.mul_le_mul_right _ (by decide))

theorem work (h : Scaled r P) (hr : 2000 ≤ r) : Mono r (Trial.work P) 11640 8768 := by
  have h₁ := h.scale.one
  exact (h.build hr).add (((((h.steps.sum h.panels h₁).mul (h.next hr)).sum
    (h.panels.mul ((h.W.scale 10).sum (Mono.const r 6) h₁)) h₁)).sum (h.control.sum h.history h₁) h₁)

end Scaled
end Rank2.Large.Trial
