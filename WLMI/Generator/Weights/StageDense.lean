import WLMI.Generator.Weights.StageCall
import WLMI.Uniformity.TwinPress

/-! # Arbitrary counted iterations with both random outward and return steps -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open LV
open Twin (draw)

theorem Proofs.WLMI.LV.Jet.nest (C : Zone) (K X Y D : C → Type) [_kf : ∀ i, Field (K i)]
    [_kd : ∀ i, DecidableEq (K i)] (b : C → ℕ)
    (f : ∀ i, X i → Y i)
    (p : ∀ i, Jet (K i) (X i) ((X i × D i) ⊕ Y i))
    (A : ∀ i, Jet (K i) (D i × Y i) (Y i)) (B : ∀ i, Build (K i) (f i) (b i))
    (k : C → ℕ)
    (gen_8 : Launch C (fun i => draw (p i).tape) (fun i => tree (p i).body))
    (gen_9 : Launch C (fun i => draw (A i).tape) (fun i => tree (A i).body))
    (gen_10 : Emits C (fun i => tree (B i).program))
    (gen_11 : Ix C k) (allow_11 : Allows C k) :
    Launch C (fun i => draw ((p i).nest (A i) (B i) (k i)).tape)
      (fun i => tree ((p i).nest (A i) (B i) (k i)).body) := by
  apply Launch.separate
  apply Makes.repeatWith (Y:=.draw ⊠ₛ .tree)
    (v:=fun i t => (draw ((p i).nest (A i) (B i) t).tape,tree ((p i).nest (A i) (B i) t).body))
    gen_11.run allow_11 _ (Makes.pair gen_8.bundle gen_9.bundle)
  · intro E j t cap u
    have hp : Launch E (fun i => draw (p (j i)).tape) (fun i => tree (p (j i)).body) :=
      Launch.separate cap.fst
    have hA : Launch E (fun i => draw (A (j i)).tape) (fun i => tree (A (j i)).body) :=
      Launch.separate cap.snd
    have hu : Launch E (fun i => draw ((p (j i)).nest (A (j i)) (B (j i)) (t i)).tape)
        (fun i => tree ((p (j i)).nest (A (j i)) (B (j i)) (t i)).body) := Launch.separate u
    have hv : Launch E
        (fun i => draw ((p (j i)).link (((p (j i)).nest (A (j i)) (B (j i)) (t i)).back (A (j i)))).tape)
        (fun i => tree ((p (j i)).link (((p (j i)).nest (A (j i)) (B (j i)) (t i)).back (A (j i)))).body) := by
      generate_from [hp,hA,hu]
    exact hv.bundle.change fun i => congrArg (fun z : Jet (K (j i)) (X (j i)) (Y (j i)) =>
      (draw z.tape,tree z.body)) (Jet.nest.eq_2 _ _ _ _).symm
  · have hb : Launch C (fun i => draw (_root_.WLMI.LV.Jet.plain (B i)).tape)
        (fun i => tree (_root_.WLMI.LV.Jet.plain (B i)).body) := by generate_from [gen_10]
    exact hb.bundle.change fun i => congrArg (fun z : Jet (K i) (X i) (Y i) =>
      (draw z.tape,tree z.body)) (Jet.nest.eq_1 _ _ _).symm

end WLMI.Setup
end

/-! # Generating the projection and price-fitting tools for dense instances -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Skin.Split.tools (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n l t b r u v g k J : C → ℕ) (P : C → Flag.Policy)
    (B : ∀ i, MM.Product (K i) (n i) (n i) (r i) (u i))
    (R : ∀ i, Flag.Glass (K i) (n i) (v i))
    (f : ∀ i, Flag.Families (K i) (n i) (J i)) (D : C → ℕ)
    (hh : ∀ i, Flag.sizeOK (P i) (n i) (J i) (D i) (g i)) (hk : ∀ i, k i ≤ n i)
    (hs : ∀ i, 100000*(n i+1)^2 + 100*((P i).error+(P i).margin) + u i+v i+
      (J i+1)*Flag.planFee (n i) (J i) (D i) ≤ t i)
    (gen_3 : Ix C n) (gen_11 : Ix C k) (gen_12 : Ix C J)
    (short_12 : Short C J)
    (gen_14 : Emits C (fun i => tree (B i).program))
    (gen_15 : Emits C (fun i => tree (R i).program))
    (gen_16 : Records.WLMI.Flag.Families C K n J f) (gen_17 : Ix C D) (short_17 : Short C D) :
    Records.WLMI.Skin.Split.Tools C K kf kd n r l P k J g t b
      (fun i => Skin.Split.tools (B i) (R i) (f i) (hh i) (hk i) (hs i)) := by
  have q := gen_16 C id (Pull.refl _) k gen_11 hk
  generate_open [WLMI.Skin.Split.tools] using [gen_3,gen_11,gen_12,short_12,
    gen_14,gen_15,gen_16,gen_17,short_17,q]

open Flag.Tiers

theorem Proofs.WLMI.Skin.Local.product (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (r s u : C → ℕ) (static_F : Sharp) (hp : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i)
    (hu : ∀ i, s i ≤ u i^22) (hR : ∀ i, r i ≤ u i^22)
    (gen_3 : Ix C r) (gen_4 : Ix C s) :
    Emits C (fun i => tree (Skin.Local.product (K:=K i) static_F (hp i) (hr i)
      (hu i) (hR i)).program) := by
  apply Makes.split (gen_4.le gen_3)
  · have p := Pull.pick (C:=C) (fun i => s i ≤ r i)
    have he (i : C.pick fun i => s i ≤ r i) : s i.val ≤ r i.val := i.property
    generate_open [WLMI.Skin.Local.product] using [gen_3.pull p,gen_4.pull p,he]
  · have p := Pull.pick (C:=C) (fun i => ¬s i ≤ r i)
    have he (i : C.pick fun i => ¬s i ≤ r i) : ¬s i.val ≤ r i.val := i.property
    generate_open [WLMI.Skin.Local.product] using [gen_3.pull p,gen_4.pull p,he]

stage_fixed WLMI.Skin.Local.nearSelect [F]
stage_fixed WLMI.Skin.Local.regular [F]
stage_fixed WLMI.Skin.Local.nearKit [F]
stage_fixed WLMI.Skin.Local.tick [W]

theorem Proofs.WLMI.Skin.Local.equipment (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n r u k J : C → ℕ) (static_F : Sharp) (h : ∀ i, Skin.Local.Size (n i) (r i) (u i) (J i))
    (hk : ∀ i, k i ≤ n i) (l b d : C → ℕ) (gen_3 : Ix C n) (allow_3 : Allows C n)
    (gen_4 : Ix C r) (gen_6 : Ix C k) (gen_7 : Ix C J) (short_7 : Short C J) :
    Records.WLMI.Skin.Split.Tools C K kf kd n r l (fun i => policy (J i) (d i)) k J
      (fun i => digits (J i)) (fun i => Skin.Local.purse static_F (n i) (u i) (J i)) b
      (fun i => Skin.Local.equipment static_F (h i) (hk i) (l i) (b i) (d i)) := by
  have f := fitters C K (fun i => (h i).length) (fun i => (h i).log)
    (fun i => (h i).index) gen_3 allow_3 gen_7 short_7
  refine @Proofs.WLMI.Skin.Split.tools C K kf kd n l _ b r _ _ _ k J _
    (fun i => _root_.WLMI.Skin.Local.product static_F (h i).length (h i).pos
      (h i).width ((h i).big.trans (h i).width))
    (fun i => _root_.WLMI.Skin.Local.regular static_F (h i).length (h i).width
      (show n i ≤ 2^J i by have := (h i).log; omega))
    _ (fun i => stride (J i)) (fun i => size (d:=d i) (by have := (h i).log; omega) (h i).index)
    hk (fun i => _root_.WLMI.Skin.Local.plan_limit static_F (h i) (d i))
    gen_3 gen_6 gen_7 short_7 ?_ ?_ f ?_ ?_
  all_goals generate_from [gen_3,gen_4,gen_6,gen_7,short_7]

end WLMI.Setup
end
