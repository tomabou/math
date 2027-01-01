import WLMI.Height.Staged
import WLMI.Generator.Weights.StageFlagOps
import WLMI.Generator.Search.StageThree
import WLMI.Recursion.SkinTools

/-! # Generators for certified recursive subroutines, specialized at the reference field -/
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

/-- Coherence makes this instantiation sufficient for building the syntax. -/
def reference := Twin.world ℚ

open Flag.Tiers

theorem Proofs.WLMI.Flag.Tiers.Pool.ff (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n J u V W : C → ℕ) (F : C → Sharp) (M : C → MM.Shapes) (S : C → MM.Square)
    (h : ∀ i, Pool (F i) (M i) (S i) (n i) (J i) (u i) (V i) (W i))
    (gen_3 : Ix C n) (allow_3 : Allows C n) (gen_4 : Ix C J) (short_4 : Short C J) :
    Records.WLMI.Flag.Families C K n J (fun i => (h i).ff) :=
  fitters C K (fun i => (h i).positive) (fun i => (h i).logarithm)
    (fun i => (h i).base.2.2) gen_3 allow_3 gen_4 short_4

def Records.WLMI.Flag.CallBound (C : Zone) (n l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (π : C → Flag.Range) (t b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Flag.CallBound (n i) (l i) (P i) (π i) (t i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Flag.CutBound (C : Zone) (n l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (π : C → Flag.Range) (s t b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Flag.CutBound (n i) (l i) (P i) (π i) (s i) (t i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Flag.Adaptive (C : Zone) (n l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (g t r b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Flag.Adaptive (n i) (l i) (P i) (g i) (t i) (r i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Flag.Opening (C : Zone) (n l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (k t b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Flag.Opening (n i) (l i) (P i) (k i) (t i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Flag.Closing (C : Zone) (n l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (k J U a u r b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Flag.Closing (n i) (l i) (P i) (k i) (J i) (U i) (a i) (u i) (r i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Flag.Tiers.Solves (C : Zone) (n J d W : C → ℕ)
    (p : ∀ i, _root_.WLMI.Flag.Tiers.Solves (n i) (J i) (d i) (W i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

end WLMI.Setup

stage_code WLMI.Flag.Tiers.policy
stage_code WLMI.Flag.CallBound.weaken
stage_code WLMI.Flag.CutBound.weaken
stage_code WLMI.Flag.base_opening
stage_code WLMI.Flag.opening_ok
stage_code WLMI.Flag.closing_ok
stage_code WLMI.Flag.combine
stage_fixed WLMI.Flag.Tiers.Pool.digitCall [F,M,S]
end

/-! # Extending a sorted prefix and dispatching on powers of two -/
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

theorem Proofs.WLMI.Flag.CallBound.liftAt (C : Zone) (n l t b c q s a : C → ℕ)
    (P Q : C → _root_.WLMI.Flag.Policy) (g : C → Flag.Range)
    (hp : ∀ i, CallBound (s i) (l i) (Q i) (g i) (t i) (b i) (c i))
    (T : ∀ i, ∀ o : Twin.World, Glass o.El (n i) (a i))
    (hT : ∀ i, coherent% (T i))
    (hn : ∀ i, 0 < n i) (hl : ∀ i, n i+n i < 2^l i)
    (h : ∀ i, FitsPolicy (P i) (Q i) (n i) (q i)) (m : C → ℕ)
    (dims : ∀ i, s i+m i=n i)
    (gen_1 : Ix C l) (gen_5 : Ix C q) (short_5 : Short C q)
    (gen_6 : Ix C s) (gen_9 : Records.WLMI.Flag.Policy C Q)
    (gen_11 : Records.WLMI.Flag.CallBound C s l Q g t b c hp)
    (gen_12 : ∀ o : C → Twin.World, Emits C (fun i => tree (T i (o i)).program))
    (gen_17 : Ix C m) :
    Records.WLMI.Flag.CutBound C n l P g s
      (fun i => liftFee (n i) (l i) (a i) (q i) (Q i).error + t i)
      (fun i => liftRisk (n i) + b i) (fun i => c i+liftTape (n i) (l i))
      (fun i => (hp i).liftAt (T i) (hT i) (hn i) (hl i) (h i) (m i) (dims i)) := by
  have he : (fun i => s i + m i) = n := funext dims
  subst n
  have w := Proofs.WLMI.Height.Local.denseCall C (fun _ => reference.El) (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) l s m a (fun i => T i reference)
    (fun i => (hp i).program reference) q (fun i => (Q i).error)
    gen_1 gen_6 gen_17 (gen_12 (fun _ => reference)) gen_11 gen_5 short_5
    gen_9.2.2.1 gen_9.2.2.2.1
  exact Proofs.WLMI.Flag.sorted C (fun _ => reference.El) (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) l (fun i => s i+m i) hn _ (gen_6.add gen_17) w

stage_code WLMI.Flag.CallBound.lift

theorem dispatch (C : Zone) (n l t b c r g J : C → ℕ) (P : C → Policy)
    (hn : ∀ i, 0 < n i) (hj : ∀ i, n i ≤ 2^J i)
    (hc : ∀ i, ∀ s, 0 < s → s ≤ n i →
      CutBound (n i) (l i) (P i) (some (g i)) s (t i+s*r i) (b i) (c i))
    (em : Ix C n) (ej : Ix C J) (sj : Short C J)
    (gen : ∀ (D : Zone) (j : D → C), Pull C D j → ∀ (a : D → ℕ), Ix D a →
      ∀ (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ n (j i)),
        Records.WLMI.Flag.CutBound D (fun i => n (j i)) (fun i => l (j i))
          (fun i => P (j i)) (fun i => some (g (j i))) a (fun i => t (j i)+a i*r (j i))
          (fun i => b (j i)) (fun i => c (j i))
          (fun i => hc (j i) (a i) (ha i) (hb i))) :
    Records.WLMI.Flag.Adaptive C n l P g (fun i => t i+dispatchTime (n i) (J i))
      r b (fun i => (J i+1)*(c i+1))
      (fun i => adaptive (hn i) (hj i) (hc i)) := by
  let V := fun i k => (selector_aux (hn i) (hc i) k).program reference
  apply Launch.iterate (z:=fun i k => draw (V i k).tape) (v:=fun i k => tree (V i k).body) ej sj
  · exact gen C id (.refl _) (fun _ => 1) (.const _) (fun _ => by decide) hn
  intro D j p k hk sk _ prev
  let a := fun i => min (n (j i)) (2^(k i+1))
  have ha : Ix D a := (em.pull p).min ((Ix.const 2).pow hk.succ (sk.add (.const 1)))
  have pos (i : D) : 0 < a i := lt_min (hn _) (by positivity)
  have left := gen D j p a ha pos (fun _ => min_le_left ..)
  have guard := Proofs.WLMI.Flag.testCode D (fun _ => reference.El) (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) (fun i => n (j i)) (fun i => l (j i)) k (em.pull p) hk sk
  exact Proofs.WLMI.LV.Jet.branch D (fun _ => reference.El) _ _ (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) _ _ (fun i => testCode (k i))
    (fun i => V (j i) (k i))
    (fun i => (hc (j i) (a i) (pos i) (min_le_left ..)).program reference) guard prev left

end WLMI.Setup
end

/-! # Generating the support-dependent part of a paired reduction -/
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

theorem Launch.split {C : Zone} {t : C → Twin.Draw} {c : C → Twin.Tree}
    {p : C → Prop} [DecidablePred p] (a : Test C p)
    (left : Launch (C.pick p) (fun i => t i.val) (fun i => c i.val))
    (right : Launch (C.pick (fun i => ¬p i)) (fun i => t i.val) (fun i => c i.val)) :
    Launch C t c :=
  ⟨Makes.split a left.1 right.1,Makes.split a left.2 right.2⟩

theorem Proofs.WLMI.Flag.Tiers.Pool.respond (C : Zone)
    (n J u V W d : C → ℕ) (static_F : Sharp) (static_M : MM.Shapes) (static_S : MM.Square)
    (h : ∀ i, Pool static_F static_M static_S (n i) (J i) (u i) (V i) (W i))
    (hd : ∀ i, d i+1 ≤ 6)
    (gen_0 : Ix C n) (gen_1 : Ix C J) (short_1 : Short C J) (gen_5 : Ix C d) :
    Records.WLMI.Flag.Adaptive C n (fun i => samples (J i))
      (fun i => _root_.WLMI.Flag.Tiers.policy (J i) (d i+1)) (fun i => Tiers.digits (J i))
      (fun i => surcharge (n i) (glassTime static_F (n i) (J i) (u i)) (J i) (d i+1)
        +dispatchTime (n i) (J i))
      W (fun i => 2*risk (J i) (d i)) (fun i => (J i+1)*(2*W i+1))
      (fun i => (h i).respond (hd i)) := by
  unfold _root_.WLMI.Flag.Tiers.Pool.respond
  refine dispatch C n _ _ _ _ _ _ J _ (fun i => (h i).positive)
    (fun i => by have := (h i).logarithm; omega) _ gen_0 gen_1 short_1 ?_
  intro D j p s hs pos bound
  generate_from [hs,gen_0.pull p,gen_1.pull p,short_1.pull p,gen_5.pull p]

def Records.WLMI.Flag.Tiers.CanBegin (C : Zone) (n J d k t W : C → ℕ)
    (p : ∀ i, _root_.WLMI.Flag.Tiers.CanBegin (n i) (J i) (d i) (k i) (t i) (W i)) : Prop :=
  Launch C (fun i => draw ((p i).opening.program reference).tape)
    (fun i => tree ((p i).opening.program reference).body)

theorem Proofs.WLMI.Flag.Tiers.CanBegin.opening (C : Zone) (n J d k t W : C → ℕ)
    (p : ∀ i, CanBegin (n i) (J i) (d i) (k i) (t i) (W i))
    (gen_6 : Records.WLMI.Flag.Tiers.CanBegin C n J d k t W p) :
    Records.WLMI.Flag.Opening C n (fun i => samples (J i)) (fun i => _root_.WLMI.Flag.Tiers.policy (J i) (d i+1))
      k (fun i => (p i).a) (fun i => (p i).b) (fun i => (p i).c) (fun i => (p i).opening) :=
  gen_6

end WLMI.Setup
end

/-! # Choosing between the base case and a recursively solved opening -/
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

theorem begin_zero (C : Zone) (n J u V W k d : C → ℕ)
    (F : Sharp) (M : MM.Shapes) (S : MM.Square)
    (h : ∀ i, Pool F M S (n i) (J i) (u i) (V i) (W i))
    (hd : ∀ i, d i+1 ≤ 6) (hk : ∀ i, k i ≤ n i)
    (hs : ∀ i, 0 < k i → Solves (startSize (n i) (k i) (J i)) (J i) (d i) (W i))
    (en : Ix C n) (_an : Allows C n) (ej : Ix C J) (sj : Short C J) (ek : Ix C k) (_ed : Ix C d)
    (zero : ∀ i, k i = 0) :
    Records.WLMI.Flag.Tiers.CanBegin C n J d k
      (fun i => glassTime F (n i) (J i) (u i)) W
      (fun i => (h i).beginning (hd i) (hk i) (hs i)) := by
  have e : k = fun _ => 0 := funext zero
  subst k
  generate_open [WLMI.Flag.Tiers.Pool.beginning,WLMI.Flag.Tiers.Pool.ff] using
    [en,ej,sj]

theorem begin_pos (C : Zone) (n J u V W k d : C → ℕ)
    (F : Sharp) (M : MM.Shapes) (S : MM.Square)
    (h : ∀ i, Pool F M S (n i) (J i) (u i) (V i) (W i))
    (hd : ∀ i, d i+1 ≤ 6) (hk : ∀ i, k i ≤ n i)
    (hs : ∀ i, 0 < k i → Solves (startSize (n i) (k i) (J i)) (J i) (d i) (W i))
    (en : Ix C n) (an : Allows C n) (ej : Ix C J) (sj : Short C J) (ek : Ix C k) (ed : Ix C d)
    (pos : ∀ i, 0 < k i)
    (recursion : Records.WLMI.Flag.Tiers.Solves C (fun i => startSize (n i) (k i) (J i))
        J d W (fun i => hs i (pos i))) :
    Records.WLMI.Flag.Tiers.CanBegin C n J d k
      (fun i => glassTime F (n i) (J i) (u i)) W
      (fun i => (h i).beginning (hd i) (hk i) (hs i)) := by
  have ne (i : C) : ¬ k i = 0 := (pos i).ne'
  have ak : Allows C k := an.down hk
  generate_open [WLMI.Flag.Tiers.Pool.beginning,WLMI.Flag.Tiers.Pool.ff] using
    [en,an,ej,sj,ek,ak,ed,ne,recursion]

theorem begin_all (C : Zone) (n J u V W k d : C → ℕ)
    (F : Sharp) (M : MM.Shapes) (S : MM.Square)
    (h : ∀ i, Pool F M S (n i) (J i) (u i) (V i) (W i))
    (hd : ∀ i, d i+1 ≤ 6) (hk : ∀ i, k i ≤ n i)
    (hs : ∀ i, 0 < k i → Solves (startSize (n i) (k i) (J i)) (J i) (d i) (W i))
    (en : Ix C n) (an : Allows C n) (ej : Ix C J) (sj : Short C J) (ek : Ix C k) (ed : Ix C d)
    (recursion : ∀ (D : Zone) (j : D → C), Pull C D j → ∀ (z : ∀ i, 0 < k (j i)),
      Records.WLMI.Flag.Tiers.Solves D (fun i => startSize (n (j i)) (k (j i)) (J (j i)))
        (fun i => J (j i)) (fun i => d (j i)) (fun i => W (j i))
        (fun i => hs (j i) (z i))) :
    Records.WLMI.Flag.Tiers.CanBegin C n J d k
      (fun i => glassTime F (n i) (J i) (u i)) W
      (fun i => (h i).beginning (hd i) (hk i) (hs i)) := by
  apply Launch.split (ek.eq (.const 0))
  · have p := Pull.pick (C:=C) (fun i => k i = 0)
    exact begin_zero (C.pick fun i => k i = 0) _ _ _ _ _ _ _ F M S (fun i => h i.val)
      (fun i => hd i.val) (fun i => hk i.val) (fun i => hs i.val)
      (en.pull p) (an.pull p) (ej.pull p) (sj.pull p) (ek.pull p) (ed.pull p) (fun i => i.property)
  · have p := Pull.pick (C:=C) (fun i => ¬ k i = 0)
    have z (i : C.pick fun i => ¬ k i = 0) : 0 < k i.val := Nat.pos_of_ne_zero i.property
    exact begin_pos (C.pick fun i => ¬ k i = 0) _ _ _ _ _ _ _ F M S (fun i => h i.val)
      (fun i => hd i.val) (fun i => hk i.val) (fun i => hs i.val)
      (en.pull p) (an.pull p) (ej.pull p) (sj.pull p) (ek.pull p) (ed.pull p) z
      (recursion _ _ p z)

theorem proceed (C : Zone) (n J u V W k d : C → ℕ)
    (F : Sharp) (M : MM.Shapes) (S : MM.Square)
    (h : ∀ i, Pool F M S (n i) (J i) (u i) (V i) (W i))
    (hd : ∀ i, d i+1 ≤ 6) (hk : ∀ i, k i ≤ n i)
    (hs : ∀ i, 0 < k i → Solves (startSize (n i) (k i) (J i)) (J i) (d i) (W i))
    (en : Ix C n) (an : Allows C n) (ej : Ix C J) (sj : Short C J) (ek : Ix C k) (ed : Ix C d)
    (ht : ∀ i, (n i)^2*(u i)^3 ≤ (k i+1)*V i)
    (recursion : ∀ (D : Zone) (j : D → C), Pull C D j → ∀ (z : ∀ i, 0 < k (j i)),
      Records.WLMI.Flag.Tiers.Solves D (fun i => startSize (n (j i)) (k (j i)) (J (j i)))
        (fun i => J (j i)) (fun i => d (j i)) (fun i => W (j i))
        (fun i => hs (j i) (z i))) :
    Records.WLMI.Flag.Tiers.Solves C n J (fun i => d i+1) (fun i => step (J i) (W i))
      (fun i => (h i).proceed (hd i) (hk i) (ht i) (hs i)) := by
  have prev := begin_all C n J u V W k d F M S h hd hk hs en an ej sj ek ed recursion
  generate_open [WLMI.Flag.Tiers.Pool.proceed] using [en,an,ej,sj,ek,ed,prev]

end WLMI.Setup
end

/-! # Three levels of the dense real-weight recursion -/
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

theorem Launch.empty {C : Zone} {t : C → Twin.Draw} {c : C → Twin.Tree}
    (impossible : ∀ _i : C, False) :
    Launch C t c :=
  ⟨(Coins.empty (C:=C)).change (fun i => (impossible i).elim),
    (Emits.leaf .copy).change (fun i => (impossible i).elim)⟩

theorem climb (C : Zone) (n J u V W d R : C → ℕ)
    (F : Sharp) (M : MM.Shapes) (S : MM.Square)
    (h : ∀ i, Pool F M S (n i) (J i) (u i) (V i) (W i))
    (hd : ∀ i, d i + 1 ≤ 6) (hr : ∀ i, n i ≤ R i * (u i)^2)
    (hs : ∀ i, ∀ s, Pool F M S s (J i) (u i) (V i) (W i) →
      s ≤ R i*Ball.quota (J i) → Solves s (J i) (d i) (W i))
    (en : Ix C n) (an : Allows C n) (ej : Ix C J) (sj : Short C J) (eu : Ix C u) (ed : Ix C d)
    (recursion : ∀ (D : Zone) (j : D → C), Pull C D j →
      ∀ (s : D → ℕ), Ix D s → Allows D s →
      ∀ (a : ∀ i, Pool F M S (s i) (J (j i)) (u (j i)) (V (j i)) (W (j i)))
        (b : ∀ i, s i ≤ R (j i)*Ball.quota (J (j i))),
      Records.WLMI.Flag.Tiers.Solves D s
        (fun i => J (j i)) (fun i => d (j i)) (fun i => W (j i))
        (fun i => hs (j i) (s i) (a i) (b i))) :
    Records.WLMI.Flag.Tiers.Solves C n J (fun i => d i+1) (fun i => step (J i) (W i))
      (fun i => (h i).climb (hd i) (hr i) (hs i)) := by
  unfold Pool.climb
  let k := fun i => n i/(u i)^2
  have ek : Ix C k := en.div (eu.power 2)
  refine proceed C n J u V W k d F M S h hd _ _ en an ej sj ek ed _ ?_
  intro D j p z
  let s := fun i => startSize (n (j i)) (k (j i)) (J (j i))
  have es : Ix D s := by
    unfold s
    generate_from [en.pull p,ek.pull p,ej.pull p]
  have as : Allows D s := (an.pull p).down (fun _ => min_le_left ..)
  have hx (i : D) : Pool F M S (s i) (J (j i)) (u (j i)) (V (j i)) (W (j i)) := by
    have hz : 0 < Ball.quota (J (j i)) := Nat.mul_pos (by decide) (h (j i)).base.2.2
    exact (h (j i)).cheaper (lt_min (h (j i)).positive (Nat.mul_pos (z i) hz)) (min_le_left ..)
  have hy (i : D) : s i ≤ R (j i)*Ball.quota (J (j i)) := by
    have hi : k (j i) ≤ R (j i) := Nat.le_of_mul_le_mul_right
      ((Nat.div_mul_le_self _ _).trans (hr (j i))) (pow_pos (h (j i)).base.1 _)
    exact (min_le_right ..).trans (Nat.mul_le_mul_right _ hi)
  dsimp only [k]
  exact recursion D j p s es as hx hy

theorem Proofs.WLMI.Flag.Tiers.Pool.bottom (C : Zone) (n J u W : C → ℕ)
    (static_F : Sharp) (static_M : MM.Shapes) (static_S : MM.Square)
    (h : ∀ i, Pool static_F static_M static_S (n i) (J i) (u i) (units (J i) (u i)) (W i))
    (hr : ∀ i, n i ≤ (u i)^6*Ball.quota (J i)*Ball.quota (J i))
    (gen_0 : Ix C n) (allow_0 : Allows C n) (gen_1 : Ix C J) (short_1 : Short C J) :
    Records.WLMI.Flag.Tiers.Solves C n J (fun _ => 1) (fun i => step (J i) (W i))
      (fun i => (h i).bottom (hr i)) := by
  unfold _root_.WLMI.Flag.Tiers.Pool.bottom
  refine proceed C n J u _ W (fun _ => 0) (fun _ => 0) static_F static_M static_S h _ _ _
    gen_0 allow_0 gen_1 short_1 (.const _) (.const _) _ ?_
  intro D j p z
  exact Launch.empty (fun i => lt_irrefl (0:ℕ) (z i))

theorem Proofs.WLMI.Flag.Tiers.Pool.mid (C : Zone) (n J u W : C → ℕ)
    (static_F : Sharp) (static_M : MM.Shapes) (static_S : MM.Square)
    (h : ∀ i, Pool static_F static_M static_S (n i) (J i) (u i) (units (J i) (u i)) (W i))
    (hr : ∀ i, n i ≤ (u i)^8*Ball.quota (J i))
    (gen_0 : Ix C n) (allow_0 : Allows C n) (gen_1 : Ix C J) (short_1 : Short C J)
    (gen_2 : Ix C u) :
    Records.WLMI.Flag.Tiers.Solves C n J (fun _ => 2) (fun i => step (J i) (step (J i) (W i)))
      (fun i => (h i).mid (hr i)) := by
  unfold _root_.WLMI.Flag.Tiers.Pool.mid
  refine climb C n J u _ _ (fun _ => 1) (fun i => (u i)^6*Ball.quota (J i))
    static_F static_M static_S (fun i => (h i).upgrade) _ _ _
    gen_0 allow_0 gen_1 short_1 gen_2 (.const 1) ?_
  intro D j p s es sa a b
  generate_from [es,sa,gen_1.pull p,short_1.pull p]

theorem Proofs.WLMI.Flag.Tiers.Pool.top (C : Zone) (n J u W : C → ℕ)
    (static_F : Sharp) (static_M : MM.Shapes) (static_S : MM.Square)
    (h : ∀ i, Pool static_F static_M static_S (n i) (J i) (u i) (units (J i) (u i)) (W i))
    (gen_0 : Ix C n) (allow_0 : Allows C n) (gen_1 : Ix C J) (short_1 : Short C J)
    (gen_2 : Ix C u) :
    Records.WLMI.Flag.Tiers.Solves C n J (fun _ => 3)
      (fun i => step (J i) (step (J i) (step (J i) (W i))))
      (fun i => (h i).top) := by
  unfold _root_.WLMI.Flag.Tiers.Pool.top
  refine climb C n J u _ _ (fun _ => 2) (fun i => (u i)^8)
    static_F static_M static_S (fun i => (h i).upgrade.upgrade) _ _ _
    gen_0 allow_0 gen_1 short_1 gen_2 (.const 2) ?_
  intro D j p s es sa a b
  generate_from [es,sa,gen_1.pull p,short_1.pull p,gen_2.pull p]

stage_fixed WLMI.Flag.Tiers.paired [F,M,S]

end WLMI.Setup
end

/-! # Certified projected programs and lifting back to the full set of columns -/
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

def Records.WLMI.Skin.Split.CallBound (C : Zone) (n r l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (π : C → Flag.Range) (t b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Skin.Split.CallBound (n i) (r i) (l i) (P i) (π i) (t i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Skin.Split.CutBound (C : Zone) (n r l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (π : C → Flag.Range) (s t b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Skin.Split.CutBound (n i) (r i) (l i) (P i) (π i) (s i) (t i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Skin.Split.Adaptive (C : Zone) (n r l : C → ℕ) (P : C → _root_.WLMI.Flag.Policy) (g t a b c : C → ℕ)
    (p : ∀ i, _root_.WLMI.Skin.Split.Adaptive (n i) (r i) (l i) (P i) (g i) (t i) (a i) (b i) (c i)) : Prop :=
  Launch C (fun i => draw ((p i).program reference).tape) (fun i => tree ((p i).program reference).body)

def Records.WLMI.Skin.Split.Lookups (C : Zone) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n u : C → ℕ) (U : ∀ i, @Split.Lookups (K i) (kf i) (kd i) (n i) (u i)) : Prop :=
  ∀ (s m : C → ℕ) (e : ∀ i, s i + m i = n i), Ix C s → Ix C m →
    Emits C (fun i => tree (U i (e i)).program)

stage_code WLMI.Skin.Split.testCode
stage_code WLMI.Skin.Split.CallBound.weaken
stage_code WLMI.Skin.Split.CutBound.weaken

theorem Proofs.WLMI.Skin.Split.CallBound.liftAt (C : Zone) (n l t b c q r s a u : C → ℕ)
    (P Q : C → _root_.WLMI.Flag.Policy) (g : C → Flag.Range)
    (hp : ∀ i, Split.CallBound (s i) (r i) (l i) (Q i) (g i) (t i) (b i) (c i))
    (T : ∀ i, ∀ o : Twin.World, Skin.Kit o.El (n i) (r i) (a i))
    (eT : ∀ i, coherent% (T i))
    (U : ∀ i, ∀ o : Twin.World, Split.Lookups o.El (n i) (u i))
    (eU : ∀ i, ∀ {s m : ℕ} (he : s+m=n i), coherent% (fun o : Twin.World => U i o he))
    (hn : ∀ i, 0 < n i) (hl : ∀ i, n i+n i < 2^l i)
    (h : ∀ i, FitsPolicy (P i) (Q i) (n i) (q i)) (m : C → ℕ)
    (dims : ∀ i, s i+m i=n i)
    (gen_1 : Ix C l) (gen_5 : Ix C q) (short_5 : Short C q)
    (gen_6 : Ix C r) (gen_7 : Ix C s) (gen_11 : Records.WLMI.Flag.Policy C Q)
    (gen_13 : Records.WLMI.Skin.Split.CallBound C s r l Q g t b c hp)
    (gen_14 : ∀ o : C → Twin.World, Records.WLMI.Skin.Kit C (fun i => (o i).El)
      (fun i => (o i).scalar) (fun i => (o i).zeroTest) n r a (fun i => T i (o i)))
    (gen_16 : ∀ o : C → Twin.World, @Records.WLMI.Skin.Split.Lookups C (fun i => (o i).El)
      (fun i => (o i).scalar) (fun i => (o i).zeroTest) n u (fun i => U i (o i)))
    (gen_21 : Ix C m) :
    Records.WLMI.Skin.Split.CutBound C n r l P g s
      (fun i => Split.fee (n i) (r i) (l i) (a i) (u i) (q i) (Q i).error + t i)
      (fun i => Skin.downRisk (n i) + b i) (fun i => c i+Split.tape (n i) (l i))
      (fun i => (hp i).liftAt (T i) (eT i) (U i) (eU i) (hn i) (hl i) (h i) (m i) (dims i)) := by
  have he : (fun i => s i + m i) = n := funext dims
  subst n
  have w := Proofs.WLMI.Height.Local.wideCall C (fun _ => reference.El) (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) s m r l a u (fun i => T i reference)
    (fun i => ⟨0,hn i⟩) (fun i => U i reference (dims i))
    (fun i => (hp i).program reference) q (fun i => (Q i).error)
    gen_7 gen_21 gen_6 gen_1 (gen_14 (fun _ => reference)) (.const 0)
    (gen_16 (fun _ => reference) s m dims gen_7 gen_21)
    gen_13 gen_5 short_5 gen_11.2.2.1 gen_11.2.2.2.1
  exact Proofs.WLMI.Skin.Split.sorted C (fun _ => reference.El) (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) (fun i => s i+m i) l r hn _ (gen_7.add gen_21) gen_6 w

stage_code WLMI.Skin.Split.CallBound.lift

end WLMI.Setup
end

/-! # Output-sensitive dispatch for the compact representation -/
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

theorem projected_dispatch (C : Zone) (n L l t b c r g J : C → ℕ) (P : C → Policy)
    (hn : ∀ i, 0 < n i) (hj : ∀ i, n i ≤ 2^J i)
    (hc : ∀ i, ∀ s, 0 < s → s ≤ n i →
      Split.CutBound (n i) (L i) (l i) (P i) (some (g i)) s (t i+s*r i) (b i) (c i))
    (em : Ix C n) (ej : Ix C J) (sj : Short C J)
    (gen : ∀ (D : Zone) (j : D → C), Pull C D j → ∀ (a : D → ℕ), Ix D a →
      ∀ (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ n (j i)),
        Records.WLMI.Skin.Split.CutBound D (fun i => n (j i)) (fun i => L (j i)) (fun i => l (j i))
          (fun i => P (j i)) (fun i => some (g (j i))) a (fun i => t (j i)+a i*r (j i))
          (fun i => b (j i)) (fun i => c (j i))
          (fun i => hc (j i) (a i) (ha i) (hb i))) :
    Records.WLMI.Skin.Split.Adaptive C n L l P g (fun i => t i+dispatchTime (n i) (J i))
      r b (fun i => (J i+1)*(c i+1))
      (fun i => Split.adaptive (hn i) (hj i) (hc i)) := by
  let V := fun i k => (Split.selector_aux (hn i) (hc i) k).program reference
  apply Launch.iterate (z:=fun i k => draw (V i k).tape) (v:=fun i k => tree (V i k).body) ej sj
  · exact gen C id (.refl _) (fun _ => 1) (.const _) (fun _ => by decide) hn
  intro D j p k hk sk _ prev
  let a := fun i => min (n (j i)) (2^(k i+1))
  have ha : Ix D a := (em.pull p).min ((Ix.const 2).pow hk.succ (sk.add (.const 1)))
  have pos (i : D) : 0 < a i := lt_min (hn _) (by positivity)
  have left := gen D j p a ha pos (fun _ => min_le_left ..)
  have guard := Proofs.WLMI.Skin.Split.testCode D (fun _ => reference.El) (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) (fun i => n (j i)) (fun i => L (j i)) (fun i => l (j i)) k (em.pull p) hk sk
  exact Proofs.WLMI.LV.Jet.branch D (fun _ => reference.El) _ _ (fun _ => reference.scalar)
    (fun _ => reference.zeroTest) _ _ (fun i => Split.testCode (k i))
    (fun i => V (j i) (k i))
    (fun i => (hc (j i) (a i) (pos i) (min_le_left ..)).program reference) guard prev left

end WLMI.Setup
end
