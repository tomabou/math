import WLMI.Generator.Weights.StageLocal
import WLMI.Generator.Search.StageFar
import WLMI.Recursion.LongRisk
import WLMI.Recursion.LongSolve
import WLMI.Generator.Weights.StageSurvey

/-! # Dispatch on the number of projected columns, with explicit generation costs -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Flag LV
open Twin (draw)

open WLMI.Flag.Tiers

open WLMI.Skin

theorem Proofs.WLMI.Skin.Local.digit_any (C : Zone) (n r s u J d : C → ℕ)
    (static_F : Sharp) (static_W : Spine.Supply) (static_M : MM.Shapes) (static_S : MM.Square)
    (h : ∀ i, Local.Size (n i) (r i) (u i) (J i)) (hs : ∀ i, 0 < s i)
    (he : ∀ i, s i ≤ n i) (hd : ∀ i, d i ≤ 6)
    (gen_1 : Ix C r) (gen_2 : Ix C s) (allow_2 : Allows C s)
    (gen_4 : Ix C J) (short_4 : Short C J) (gen_5 : Ix C d) :
    Records.WLMI.Skin.Split.CallBound C s r (fun i => samples (J i))
      (fun i => policy (J i) (d i)) (fun i => some (Tiers.digits (J i)))
      (fun i => s i*(2*Local.allowance static_F static_W static_M static_S (J i) (u i)))
      (fun i => risk (J i) 0)
      (fun i => Local.credit static_F static_W static_M static_S (n i) (J i) (u i))
      (fun i => Local.digit_any static_F static_W static_M static_S (h i) (hs i) (he i) (hd i)) := by
  apply Launch.split (gen_2.le gen_1)
  · have p := Pull.pick (C:=C) (fun i => s i ≤ r i)
    have hz (i : C.pick fun i => s i ≤ r i) : s i.val ≤ r i.val := i.property
    generate_open [WLMI.Skin.Local.digit_any] using
      [hz,gen_1.pull p,gen_2.pull p,gen_4.pull p,short_4.pull p,gen_5.pull p]
  · have p := Pull.pick (C:=C) (fun i => ¬s i ≤ r i)
    have hz (i : C.pick fun i => ¬s i ≤ r i) : ¬s i.val ≤ r i.val := i.property
    generate_open [WLMI.Skin.Local.digit_any] using
      [hz,gen_1.pull p,gen_2.pull p,allow_2.pull p,gen_4.pull p,short_4.pull p,
        short_4.allows.pull p,gen_5.pull p]

theorem Proofs.WLMI.Skin.Local.adaptive (C : Zone) (n r u J : C → ℕ)
    (static_F : Sharp) (static_W : Spine.Supply) (static_M : MM.Shapes) (static_S : MM.Square)
    (h : ∀ i, Local.Size (n i) (r i) (u i) (J i))
    (gen_0 : Ix C n) (allow_0 : Allows C n) (gen_1 : Ix C r) (gen_3 : Ix C J) (short_3 : Short C J) :
    Records.WLMI.Skin.Split.Adaptive C n r (fun i => samples (J i))
      (fun i => policy (J i) 4) (fun i => Tiers.digits (J i))
      (fun i => 2*Local.purse static_F (n i) (u i) (J i))
      (fun i => 2*Local.allowance static_F static_W static_M static_S (J i) (u i))
      (fun i => 2*risk (J i) 3)
      (fun i => Local.optionTape (J i) (Local.cut (n i) (u i))
        (Local.allowance static_F static_W static_M static_S (J i) (u i)))
      (fun i => Local.adaptive static_F static_W static_M static_S (h i)) := by
  unfold _root_.WLMI.Skin.Local.adaptive Records.WLMI.Skin.Split.Adaptive
  refine projected_dispatch C n r (fun i => samples (J i))
    (fun i => Local.purse static_F (n i) (u i) (J i)) (fun i => 2*risk (J i) 3)
    (fun i => 2*((Local.cut (n i) (u i)+1)*
      Local.allowance static_F static_W static_M static_S (J i) (u i)))
    (fun i => 2*Local.allowance static_F static_W static_M static_S (J i) (u i))
    (fun i => Tiers.digits (J i)) J (fun i => policy (J i) 4)
    (fun i => (h i).length) (fun i => by have := (h i).log; omega)
    _ gen_0 gen_3 short_3 ?_
  intro D j p s es hs hn
  generate_from [gen_0.pull p,gen_1.pull p,es,(allow_0.pull p).down hn,gen_3.pull p,short_3.pull p]

stage_fixed WLMI.Skin.Local.run [F,W,M,S]

end WLMI.Setup
end

/-!
# Parameters captured by the large-instance recursion

The search over batch widths is charged for up to (n+1) times the buffer
width. Reindexing a recursion level or shrinking its set of columns
preserves the same allowance.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Flag LV
open Twin (draw)

open WLMI.Flag.Tiers

open WLMI.Skin

open WLMI.Skin.Long

stage_code WLMI.Skin.Long.plan
stage_code WLMI.Skin.Long.relax

structure Layout (C : Zone) (n r u J L : C → ℕ) {D : ℕ}
    (Z : ∀ i, Menu.Stock (samples (L i)) (L i) (L i^D)) : Prop where
  size : Ix C n
  rank : Ix C r
  side : Ix C u
  depth : Ix C J
  small : Short C J
  scale : Ix C L
  brief : Short C L
  widths : Allows C (fun i => Long.buffer (r i)*(n i+1))
  offer : Offer.Available C (fun i => samples (L i)) L (fun i => L i^D) Z

namespace Layout
variable {C E : Zone} {n r u J L B s : C → ℕ} {D : ℕ}
  {Z : ∀ i, Menu.Stock (samples (L i)) (L i) (L i^D)}

theorem allowed (g : Layout C n r u J L Z) : Allows C n :=
  g.widths.down fun i => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
    (show 0 < Long.buffer (r i) by unfold Long.buffer; positivity))

theorem pull (g : Layout C n r u J L Z) {j : E → C} (p : Pull C E j) :
    Layout E (fun i => n (j i)) (fun i => r (j i)) (fun i => u (j i))
      (fun i => J (j i)) (fun i => L (j i)) (fun i => Z (j i)) :=
  ⟨g.size.pull p,g.rank.pull p,g.side.pull p,g.depth.pull p,g.small.pull p,
    g.scale.pull p,g.brief.pull p,g.widths.pull p,g.offer.along j⟩

theorem shrink (g : Layout C n r u J L Z) (es : Ix C s) (h : ∀ i, s i ≤ n i) :
    Layout C s r u J L Z :=
  ⟨es,g.rank,g.side,g.depth,g.small,g.scale,g.brief,
    g.widths.down (fun i => Nat.mul_le_mul_left _ (Nat.succ_le_succ (h i))),g.offer⟩

theorem supply (g : Layout C n r u J L Z) (e : ∀ i, Region (n i) (r i) (u i) (J i) (L i))
    (ho : ∀ i, ¬ Local.close (n i) (r i)) :
    Records.WLMI.Menu.Supply C n
      (fun i => Menu.space (Long.buffer (r i)) (Rapid.depth (n i+n i)))
      (fun i => Long.buffer (r i)) (fun i => Rapid.depth (n i+n i))
      (fun i => samples (L i)) (fun i => L i^D) (fun i => (e i).supply (Z i) (ho i)) := by
  refine ⟨⟨g.size,?_,?_,?_,?_,?_,g.scale,g.brief,g.offer⟩,g.widths⟩
  all_goals generate_from [g.size,g.rank,g.scale,g.brief]

end Layout

end WLMI.Setup
end

/-! # Generation of both kinds of calls on rounded weights -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Flag LV
open Twin (draw)

open WLMI.Flag.Tiers

open WLMI.Skin

open WLMI.Skin.Long

namespace Layout
variable {C E : Zone} {n r u J L B s : C → ℕ} {D : ℕ}
  {Z : ∀ i, Menu.Stock (samples (L i)) (L i) (L i^D)}

  {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square}
  {k : ℕ}
  (g : Layout C n r u J L Z)
  (p : ∀ i, Rates F W M S (L i) (B i)) (e : ∀ i, Region (n i) (r i) (u i) (J i) (L i))

include g

theorem buffer_allowed : Allows C (fun i => Long.buffer (r i)) :=
  g.widths.down (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem far (ho : ∀ i, ¬ Local.close (n i) (r i)) (hk : k ≤ 100) (v : ℕ) :
    Records.WLMI.Skin.Split.CallBound C n r (fun i => samples (L i))
      (fun i => Long.plan (J i) (L i) k) (fun i => some (Tiers.digits (L i)))
      (fun i => n i * (2*Long.budget (B i) (u i) D v)) (fun i => Tiers.risk (L i) 0)
      (fun i => Long.purse (B i) (n i) (u i))
      (fun i => (p i).far (e i) (Z i) (ho i) hk v) := by
  generate_open [WLMI.Skin.Long.Rates.far] using
    [g.supply e ho,g.size,g.allowed,g.rank,g.depth,g.small,g.scale,g.brief,g.brief.allows,
      g.buffer_allowed,Ix.const (C:=C) k,Short.const (C:=C) k]

theorem digit (es : Ix C s) (hs : ∀ i, 0 < s i) (hn : ∀ i, s i ≤ n i) (hk : k ≤ 100) (v : ℕ) :
    Records.WLMI.Skin.Split.CallBound C s r (fun i => samples (L i))
      (fun i => Long.plan (J i) (L i) k) (fun i => some (Tiers.digits (L i)))
      (fun i => s i * (2*Long.budget (B i) (u i) D v)) (fun i => Tiers.risk (L i) 0)
      (fun i => (Long.cut (n i) (r i) (u i)+1)*Long.budget (B i) (u i) D v)
      (fun i => (p i).digit (e i) (Z i) (hs i) (hn i) hk v) := by
  let P := fun i => r i ≤ s i ∧ ¬ s i^10 ≤ r i^11
  apply Launch.split ((g.rank.le es).and (((es.power 10).le (g.rank.power 11)).neg))
  · have t := Pull.pick (C:=C) P
    have h (i : C.pick P) : r i.val ≤ s i.val ∧ ¬ s i.val^10 ≤ r i.val^11 := i.property
    have hf := ((g.shrink es hn).pull t).far (fun i => p i.val)
      (fun i => (e i.val).inside (h i).1 (hn i.val)) (fun i => (h i).2) hk v
    generate_open [WLMI.Skin.Long.Rates.digit] using [h,hf]
  · have t := Pull.pick (C:=C) (fun i => ¬P i)
    have h (i : C.pick fun i => ¬P i) : ¬(r i.val ≤ s i.val ∧ ¬ s i.val^10 ≤ r i.val^11) := i.property
    generate_open [WLMI.Skin.Long.Rates.digit] using
      [h,g.rank.pull t,es.pull t,(g.allowed.down hn).pull t,g.scale.pull t,g.brief.pull t]

end Layout

end WLMI.Setup
end

/-! # The full-sample and subsampling branches of the estimator -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Survey.trial (C : Zone) (m n b J l k : C → ℕ)
    (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] (r : C → ℕ)
    (R : ∀ i, Survey.Room (n i) (m i) (r i) (k i) (J i) (l i)) (hb : ∀ i, k i ≤ b i)
    (hd : ∀ i, b i ≤ n i)
    (gen_0 : Ix C m) (gen_1 : Ix C n) (allow_1 : Allows C n)
    (gen_2 : Ix C b) (gen_3 : Ix C J) (short_3 : Short C J) :
    Records.WLMI.Survey.Trial C K kf kd n m r b J l
      (fun i => Survey.trial (R i) (hb i) (hd i)) := by
  refine ⟨Makes.split (gen_0.eq gen_1) ?_ ?_,trivial⟩
  · have p := Pull.pick (C:=C) (fun i => m i = n i)
    have hm (i : C.pick fun i => m i = n i) : m i.val = n i.val := i.property
    generate_open [WLMI.Survey.trial] using [gen_0.pull p,gen_1.pull p,gen_2.pull p,
      (allow_1.down hd).pull p,gen_3.pull p,short_3.pull p,hm]
  · have p := Pull.pick (C:=C) (fun i => ¬m i = n i)
    have hm (i : C.pick fun i => ¬m i = n i) : ¬m i.val = n i.val := i.property
    have a : Allows C (fun i => Survey.allowance (n i) (m i) (b i)) :=
      allow_1.down (fun i => (min_le_left ..).trans (R i).fits)
    generate_open [WLMI.Survey.trial] using [gen_0.pull p,gen_1.pull p,gen_2.pull p,
      a.pull p,gen_3.pull p,short_3.pull p,hm]

theorem Proofs.WLMI.Far.look (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] (n s m : C → ℕ)
    (e : ∀ i, s i + m i = n i) (gen_4 : Ix C s) (gen_5 : Ix C m) :
    Emits C (fun i => tree (Far.look (K:=K i) (e i)).program) := by
  have es := gen_4
  have em := gen_5
  apply Makes.split ((Ix.const 0).lt es)
  · have p := Pull.pick (C:=C) (fun i => 0 < s i)
    have he (i : C.pick fun i => 0 < s i) : 0 < s i.val := i.property
    generate_open [WLMI.Far.look] using [es.pull p,em.pull p,he]
  · have p := Pull.pick (C:=C) (fun i => ¬0 < s i)
    have he (i : C.pick fun i => ¬0 < s i) : ¬0 < s i.val := i.property
    generate_open [WLMI.Far.look] using [es.pull p,em.pull p,he]

end WLMI.Setup
end

/-! # Doubling a width subject to a lower bound -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

theorem Makes.doublingAbove {k b s : C → ℕ}
    {v : ∀ i : C, ℕ → ∀ w : ℕ, s i ≤ w → X.El}
    (hk : Ix C k) (ht : Short C k) (hb : Ix C b) (he : ∀ i, s i ≤ b i)
    (z : ∀ x : C → ℕ, Ix C x → ∀ hx : ∀ i, s i ≤ x i,
      Makes C X (fun i => v i 0 (x i) (hx i)))
    (step : ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ a : D → ℕ, Ix D a → Short D a →
      ∀ m : D → ℕ, Ix D m → ∀ hm : ∀ i, s (j i) ≤ m i,
      Makes D X (fun i => v (j i) (a i) (2*m i) ((hm i).trans (by omega))) →
      Makes D X (fun i => v (j i) (a i+1) (m i) (hm i))) :
    Makes C X (fun i => v i (k i) (b i) (he i)) := by
  have P (i : C) (a : ℕ) : s i ≤ width (b i) (k i) a :=
    (he i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have same (i : C) (a x y : ℕ) (px py) (e : x = y) :
      v i a x px = v i a y py := by subst x; rfl
  apply Makes.change (u:=fun i => v i (k i) (width (b i) (k i) (k i)) (P i _))
    _ (fun i => same _ _ _ _ _ _ (by simp [width]))
  refine Makes.iterate (v:=fun i a => v i a (width (b i) (k i) a) (P i _)) hk.run ht ?_ ?_
  · exact z _ (hk.widthOf ht hb (Ix.const 0)) _
  intro D j p a ha hs e u
  apply step p _ ha hs _ ((hk.pull p).widthOf (ht.pull p) (hb.pull p) ha.succ)
    (fun i => P (j i) _)
  exact u.change (fun i => same _ _ _ _ _ _ (by rw [width_step _ (e i),two_mul]))

end WLMI.Setup
end

/-! # The bounded sampling search, with every doubled-width stage generated -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Survey.compiled (C : Zone) (m n J l k r : C → ℕ)
    (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (R : ∀ i, Survey.Room (n i) (m i) (r i) (k i) (J i) (l i)) (D j b : C → ℕ)
    (hb : ∀ i, k i ≤ b i)
    (gen_0 : Ix C m) (gen_1 : Ix C n) (allow_1 : Allows C n)
    (gen_2 : Ix C J) (short_2 : Short C J)
    (gen_10 : Ix C D) (short_10 : Short C D)
    (gen_11 : Ix C j) (short_11 : Short C j) (gen_12 : Ix C b) :
    Emits C (fun i => tree (Survey.compiled (K:=K i) (R i) (D i) (j i) (b i) (hb i)).program) := by
  refine Makes.doublingAbove (X:=.tree) (s:=k)
    (v:=fun i t x h => tree (_root_.WLMI.Survey.compiled (K:=K i) (R i) (D i) t x h).program)
    gen_11 short_11 gen_12 hb ?_ ?_
  · intro x hx e
    generate_open [WLMI.Survey.compiled] using [gen_1,gen_10,short_10]
  intro E z p a ea sa t et he u
  apply Makes.split (et.lt (gen_1.pull p))
  · have q := Pull.pick (C:=E) (fun i => t i < n (z i))
    have h (i : E.pick fun i => t i < n (z i)) : t i.val < n (z i.val) := i.property
    generate_open [WLMI.Survey.compiled] using [gen_0.pull (p.trans q),gen_1.pull (p.trans q),
      allow_1.pull (p.trans q),gen_2.pull (p.trans q),short_2.pull (p.trans q),gen_10.pull (p.trans q),
      short_10.pull (p.trans q),h,et.pull q,u.pull q]
  · have q := Pull.pick (C:=E) (fun i => ¬t i < n (z i))
    have h (i : E.pick fun i => ¬t i < n (z i)) : ¬t i.val < n (z i.val) := i.property
    generate_open [WLMI.Survey.compiled] using [gen_1.pull (p.trans q),
      gen_10.pull (p.trans q),short_10.pull (p.trans q),h]

stage_code WLMI.Survey.initialCode
stage_code WLMI.Survey.panelCode
stage_code WLMI.Survey.polishNewCode
stage_code WLMI.Survey.plotCode
stage_code WLMI.Recover.backCode
stage_code WLMI.Recover.infoCode
stage_code WLMI.Recover.sew
stage_code WLMI.Survey.equipment
stage_code WLMI.Skin.Long.enlarge
stage_fixed WLMI.Skin.Long.Rates.tools [F,W,M,S]
stage_fixed WLMI.Skin.Final.startKit [Q]

end WLMI.Setup
end

/-! # Generating an unrounded call and lifting its solution -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Flag LV
open Twin (draw)

open WLMI.Flag.Tiers

open WLMI.Skin

open WLMI.Skin.Long

def Records.WLMI.Skin.Long.Whole (C : Zone) (n r u J L B D k : C → ℕ)
    (p : ∀ i, _root_.WLMI.Skin.Long.Whole (n i) (r i) (u i) (J i) (L i) (B i) (D i) (k i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

stage_fixed WLMI.Skin.Long.Rates.lift [F,W,M,S]
stage_fixed WLMI.Skin.Long.Rates.compact [F,W,M,S]
stage_fixed WLMI.Skin.Long.Rates.opening [F,W,M,S]

end WLMI.Setup
end

/-! # Size-dependent generation for one level of the projected algorithm -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Flag LV
open Twin (draw)

open WLMI.Flag.Tiers

open WLMI.Skin

open WLMI.Skin.Long

namespace Layout
variable {C E : Zone} {n r u J L B s : C → ℕ} {D : ℕ}
  {Z : ∀ i, Menu.Stock (samples (L i)) (L i) (L i^D)}

  {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square}
  {k : ℕ}
  (g : Layout C n r u J L Z)
  (p : ∀ i, Rates F W M S (L i) (B i)) (e : ∀ i, Region (n i) (r i) (u i) (J i) (L i))

include g

theorem adaptive (hk : k < 100) :
    Records.WLMI.Skin.Split.Adaptive C n r (fun i => samples (L i))
      (fun i => Long.plan (J i) (L i) (k+1)) (fun i => Tiers.digits (L i))
      (fun i => 2*Long.purse (B i) (n i) (u i))
      (fun i => 2*Long.budget (B i) (u i) D k) (fun i => 2*Long.risk (J i) (L i) k)
      (fun i => Local.optionTape (128*J i) (Long.cut (n i) (r i) (u i))
        (Long.budget (B i) (u i) D k))
      (fun i => (p i).adaptive (e i) (Z i) hk) := by
  unfold _root_.WLMI.Skin.Long.Rates.adaptive Records.WLMI.Skin.Split.Adaptive
  refine projected_dispatch C n r (fun i => samples (L i))
    (fun i => Long.purse (B i) (n i) (u i)) (fun i => 2*Long.risk (J i) (L i) k)
    (fun i => 2*((Long.cut (n i) (r i) (u i)+1)*Long.budget (B i) (u i) D k))
    (fun i => 2*Long.budget (B i) (u i) D k) (fun i => Tiers.digits (L i))
    (fun i => 128*J i) (fun i => Long.plan (J i) (L i) (k+1))
    (fun i => (e i).pos) (fun i => by have := (e i).log; omega)
    _ g.size ((Ix.const _).mul g.depth) ((Short.const _).mul g.small) ?_
  intro E j t s es hs hn
  have hf := (g.pull t).digit (fun i => p (j i)) (fun i => e (j i)) es hs hn hk.le k
  generate_from [g.size.pull t,g.rank.pull t,g.depth.pull t,g.small.pull t,g.scale.pull t,
    g.brief.pull t,es,hf,Ix.const (C:=E) k]

theorem advance (hk : k < 100)
    (h : ∀ i, Whole (Long.child (n i) (r i) (u i) (J i)) (r i) (u i) (J i) (L i) (B i) D k)
    (gen : Records.WLMI.Skin.Long.Whole C
      (fun i => Long.child (n i) (r i) (u i) (J i)) r u J L B (fun _ => D) (fun _ => k) h) :
    Records.WLMI.Skin.Long.Whole C n r u J L B (fun _ => D) (fun _ => k+1)
      (fun i => (p i).advance (e i) (Z i) hk (h i)) := by
  have ha := g.adaptive p e hk
  have hd := g.digit p e g.size (fun i => (e i).pos) (fun _ => le_rfl) hk k
  unfold WLMI.Skin.Long.Rates.advance
  generate_from
    [g.size,g.allowed,g.rank,g.side,g.depth,g.small,g.scale,g.brief,
      g.brief.allows,gen,ha,hd,Ix.const (C:=C) k]

end Layout

end WLMI.Setup
end

/-! # The depth-bounded recursion on the number of remaining columns -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Flag LV
open Twin (draw)

open WLMI.Flag.Tiers

open WLMI.Skin

open WLMI.Skin.Long

namespace Layout
variable {C E : Zone} {n r u J L B s : C → ℕ} {D : ℕ}
  {Z : ∀ i, Menu.Stock (samples (L i)) (L i) (L i^D)}

  {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square}
  {k : ℕ}
  (g : Layout C n r u J L Z)
  (p : ∀ i, Rates F W M S (L i) (B i)) (e : ∀ i, Region (n i) (r i) (u i) (J i) (L i))

include g

theorem solve (hk : k ≤ 100) (hs : ∀ i, n i ≤ r i * u i^k) :
    Records.WLMI.Skin.Long.Whole C n r u J L B (fun _ => D) (fun _ => k)
      (fun i => (p i).solve (e i) (Z i) hk (hs i)) := by
  induction k generalizing C with
  | zero =>
    generate_open [WLMI.Skin.Long.Rates.solve] using
      [g.size,g.allowed,g.rank,g.side,g.scale,g.brief]
  | succ k ih =>
    let P := fun i => n i^10 ≤ r i^11
    apply Launch.split ((g.size.power 10).le (g.rank.power 11))
    · have t := Pull.pick (C:=C) P
      have h (i : C.pick P) : n i.val^10 ≤ r i.val^11 := i.property
      generate_open [WLMI.Skin.Long.Rates.solve] using
        [h,g.size.pull t,g.allowed.pull t,g.rank.pull t,g.side.pull t,g.scale.pull t,g.brief.pull t]
    · let E := C.pick fun i => ¬P i
      have t := Pull.pick (C:=C) (fun i => ¬P i)
      have h (i : E) : ¬ n i.val^10 ≤ r i.val^11 := i.property
      let c := fun i => Long.child (n i) (r i) (u i) (J i)
      have ec : Ix C c := by unfold c; generate_from [g.size,g.rank,g.side,g.depth]
      have he (i : E) := (e i.val).inside (e i.val).child_pos (e i.val).child_le
      have hc (i : E) : c i.val ≤ r i.val * u i.val^k := by
        have hz := hs i.val
        rw [pow_succ,← mul_assoc] at hz
        exact Nat.le_of_mul_le_mul_right (((e i.val).smaller (h i)).trans hz) (e i.val).unit
      have a := ih ((g.shrink ec (fun i => (e i).child_le)).pull t)
        (fun i => p i.val) he (by omega) hc
      have b := (g.pull t).advance (fun i => p i.val) (fun i => e i.val) hk _ a
      generate_open [WLMI.Skin.Long.Rates.solve] using [h,b]

end Layout

end WLMI.Setup
end
