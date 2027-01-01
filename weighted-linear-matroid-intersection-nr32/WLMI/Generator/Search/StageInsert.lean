import WLMI.Generator.Linear.StageHalves
import WLMI.Generator.Search.StageInsertData

/-! # A growing block width with a checked capacity constraint -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

variable {k b s : C → ℕ}

theorem Makes.growing {v : ∀ i : C, ∀ a w : ℕ, 0 < w → w*2^a ≤ s i → X.El}
    (hk : Ix C k) (ht : Short C k) (hb : Ix C b)
    (hp : ∀ i, 0 < b i) (he : ∀ i, b i*2^(k i) ≤ s i)
    (z : ∀ x : C → ℕ, Ix C x → ∀ hx : ∀ i, 0 < x i, ∀ e : ∀ i, x i*2^0 ≤ s i,
      Makes C X (fun i => v i 0 (x i) (hx i) (e i)))
    (step : ∀ {D : Zone} {j : D → C}, Pull C D j → ∀ a : D → ℕ, Ix D a → Short D a →
      ∀ m : D → ℕ, Ix D m → ∀ hm : ∀ i, 0 < m i, ∀ e : ∀ i, m i*2^(a i+1) ≤ s (j i),
      Makes D X (fun i => v (j i) (a i) (m i + m i) (add_pos (hm i) (hm i))
        (by have := e i; rw [pow_succ] at this; rw [add_mul]; rw [← mul_assoc] at this; omega)) →
      Makes D X (fun i => v (j i) (a i+1) (m i) (hm i) (e i))) :
    Makes C X (fun i => v i (k i) (b i) (hp i) (he i)) := by
  have W (i : C) (a : ℕ) (e : a ≤ k i) : width (b i) (k i) a * 2^a ≤ s i := by
    rw [width_bound e]; exact he i
  have P (i : C) (a : ℕ) : 0 < width (b i) (k i) a :=
    Nat.mul_pos (hp i) (by positivity)
  have same (i : C) (a x y : ℕ) (px ex py ey) (e : x = y) :
      v i a x px ex = v i a y py ey := by subst x; rfl
  apply Makes.change (u:=fun i => v i (k i) (width (b i) (k i) (k i)) (P i _) (W i _ le_rfl))
    _ (fun i => same _ _ _ _ _ _ _ _ (by simp [width]))
  refine Makes.upTo (v:=fun i a u => v i a (width (b i) (k i) a) (P i _) (W i _ u)) hk ht ?_ ?_
  · exact z _ (hk.widthOf ht hb (Ix.const 0)) _ _
  intro D j p a ha hs e u
  apply step p _ ha hs _ ((hk.pull p).widthOf (ht.pull p) (hb.pull p) ha.succ)
    (fun i => P (j i) _) (fun i => W (j i) _ (e i))
  exact u.change (fun i => same _ _ _ _ _ _ _ _ (width_step _ (e i)))

end WLMI.Setup
end

/-! # Assembling all bucket insertions with their size-specific oracles -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Conga.inserter (C : Zone) (K X : C → Type) [kf : ∀ i, Field (K i)]
    (m d l h S : C → ℕ) [kd : ∀ i, DecidableEq (K i)]
    (J : ∀ i, Conga.Device (K i) (X i) (d i) (m i) (S i) (h i) (l i)) (k b : C → ℕ)
    (hb : ∀ i, 0 < b i) (hs : ∀ i, b i*2^(k i) ≤ S i) (hh : ∀ i, S i ≤ 2^(h i))
    (gen_3 : Ix C m) (gen_4 : Ix C d) (gen_5 : Ix C l) (gen_6 : Ix C h) (short_6 : Short C h) (gen_7 : Ix C S)
    (gen_9 : Records.WLMI.Conga.Device C K X kf kd d m S h l J)
    (gen_10 : Ix C k) (short_10 : Short C k) (gen_11 : Ix C b) :
    Records.WLMI.Conga.Inserter C K X kf m d l h S kd J k b
      (fun i => Conga.inserter (J i) (k i) (b i) (hb i) (hs i) (hh i)) := by
  refine ⟨Makes.growing (X:=.tree) (s:=S)
    (v:=fun i a x u e => tree (_root_.WLMI.Conga.inserter (J i) a x u e (hh i)).code)
    gen_10 short_10 gen_11 hb hs ?_ ?_,trivial⟩
  · intro x hx hp he
    generate_open [WLMI.Conga.inserter] using [hx,gen_9]
  · intro D j p a ha ht t et hp he u
    have prev : Records.WLMI.Conga.Inserter D (fun i => K (j i)) (fun i => X (j i))
        (fun i => kf (j i)) (fun i => m (j i)) (fun i => d (j i)) (fun i => l (j i))
        (fun i => h (j i)) (fun i => S (j i)) (fun i => kd (j i))
        (fun i => J (j i)) a (fun i => t i+t i)
        (fun i => _root_.WLMI.Conga.inserter (J (j i)) (a i) _ (add_pos (hp i) (hp i))
          (by have := he i; rw [pow_succ,← mul_assoc] at this; rw [add_mul]; omega) (hh (j i))) :=
      ⟨u,trivial⟩
    generate_open [WLMI.Conga.inserter] using [gen_3.pull p,gen_4.pull p,gen_5.pull p,
      gen_6.pull p,gen_7.pull p,lift_stage gen_9 along p,short_6.pull p,ha,ht,et,prev]

stage_code WLMI.Conga.closeCode
stage_code WLMI.Conga.prepareCode
stage_code WLMI.Conga.lookup
stage_code WLMI.Conga.operation
stage_code WLMI.Conga.spawn

end WLMI.Setup
end
