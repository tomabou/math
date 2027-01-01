import WLMI.Generator.Linear.StagePower

/-! # Generating both orientations, including the arithmetic search parameters -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Design

theorem Proofs.WLMI.Design.Factory.generator (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (l : C → ℕ) (static_F : Factory) (t : C → ℕ) (hl : ∀ i, 0 < l i)
    (gen_3 : Ix C l) (gen_5 : Ix C t) (short_5 : Short C t) :
    Emits C (fun i => tree (static_F.generator (K:=K i) (t i) (hl i)).program) := by
  generate_open [WLMI.Design.Factory.generator,WLMI.Design.smallCode,WLMI.Design.headsCode]
    using [gen_3,gen_5,short_5]

stage_fixed WLMI.Design.Factory.productLeft [F]
stage_fixed WLMI.Design.Factory.productRight [F]

end WLMI.Setup
end

/-! # One stock of both orientations, with the generation cost at every shape -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

namespace Offer
open Design Weave Filter

variable (F : Factory) {d T B : ℕ} (e : F.Scale d T)

def stock {J l : ℕ} (hj : 1 ≤ J) (hT : T ≤ J) (hl : 2*J ≤ l)
    (f : F.overhead d T J ≤ J^B) : Menu.Stock l J (J^B) where
  get {m n w} hm hn hw _ sn a b :=
    have sw := (Nat.le_self_pow (by decide : 2 ≠ 0) w).trans (b.trans sn)
    have h := F.radius_small e hT sw
    have hp : 0 < F.volume d T J m n :=
      (Nat.mul_pos hm hn).trans_le (F.volume_large _ _ hj m n)
    have hl' : 0 < l := by omega
    have qual := F.qualified e hw a b h hl' hl
    have bound := (F.price_bound e hj hm hn hw a b h).trans (Nat.mul_le_mul_right _ f)
    ((F.commonLeft hp hl' qual).limit bound,(F.commonRight hp hl' qual).limit bound)

theorem grants (C : Zone) (J l : C → ℕ)
    (hj : ∀ i, 1 ≤ J i) (hT : ∀ i, T ≤ J i) (hl : ∀ i, 2*J i ≤ l i)
    (f : ∀ i, F.overhead d T (J i) ≤ J i^B) :
    Available C l J (fun i => J i^B) (fun i => stock F e (hj i) (hT i) (hl i) (f i)) := by
  intro D z K kf kd m n w el ej sj em en ew s
  let t := fun i => F.radius d T (w i)
  let P := fun i => F.volume d T (J (z i)) (m i) (n i)
  let q := fun i => Factory.stretch d (t i)
  have h (i : D) : t i ≤ 2*J (z i) := F.radius_small e (hT (z i))
    ((Nat.le_self_pow (by decide : 2 ≠ 0) (w i)).trans ((s i).fits.trans (s i).cols))
  have hp (i : D) : 0 < P i :=
    (Nat.mul_pos (s i).large (s i).thick).trans_le (F.volume_large _ _ (hj (z i)) _ _)
  have hl' (i : D) : 0 < l (z i) := by have := hl (z i); have := hj (z i); omega
  have qual (i : D) := F.qualified e (s i).thin (s i).ratio (s i).fits (h i) (hl' i) (hl (z i))
  have et : Ix D t := by unfold t; generate_from [ew]
  have st : Short D t := ((Short.const 2).mul sj).down h
  have ep : Ix D P := by unfold P; generate_from [em,en,ej]
  have eq : Ix D q := by unfold q; generate_from [et,st]
  exact ⟨(Proofs.WLMI.Design.Factory.productLeft D K kf kd _ m n t (fun _ => d) w F P q
    hp hl' qual el em en et st (Ix.const _) ew ep eq).1,
    (Proofs.WLMI.Design.Factory.productRight D K kf kd _ m n t (fun _ => d) w F P q
    hp hl' qual el em en et st (Ix.const _) ew ep eq).1⟩

structure Catalog where
  exponent : ℕ
  floor : ℕ
  get : ∀ {J l : ℕ}, floor ≤ J → 2*J ≤ l → Menu.Stock l J (J^exponent)
  generates : ∀ (C : Zone) (J l : C → ℕ) (hj : ∀ i, floor ≤ J i) (hl : ∀ i, 2*J i ≤ l i),
    Available C l J (fun i => J i^exponent) (fun i => get (hj i) (hl i))

theorem catalog : Nonempty Catalog := by
  obtain ⟨F⟩ := factory
  obtain ⟨d,T,e⟩ := F.scaling
  obtain ⟨B,h⟩ := F.overhead_poly d T
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨⟨B,1+T+N,fun {J l} hj hl => stock F e (by omega) (by omega) hl
    (hN J (by omega)),?_⟩⟩
  intro C J l hj hl
  exact grants F e C J l (fun i => by have := hj i; omega)
    (fun i => by have := hj i; omega) hl (fun i => hN _ (by have := hj i; omega))

end Offer

end WLMI.Setup
end
