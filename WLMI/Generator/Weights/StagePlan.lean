import WLMI.Generator.Weights.StageFlagData

/-! # Generating each member of the family of fitting routines -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Flag.fitter (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n b J : C → ℕ) (hn : ∀ i, 0 < n i) (hb : ∀ i, b i ≤ 2*n i)
    (hj : ∀ i, n i+n i+n i ≤ 2^(J i)) (hp : ∀ i, 0 < J i)
    (gen_3 : Ix C n) (gen_4 : Ix C b) (allow_4 : Allows C b)
    (gen_5 : Ix C J) (short_5 : Short C J) :
    Records.WLMI.Flag.Fitter C K kf kd n b J
      (fun i => Flag.fitter (hn i) (hb i) (hj i) (hp i)) := by
  refine ⟨Makes.split (gen_4.eq (Ix.const 0)) ?_ ?_,trivial⟩
  · have p := Pull.pick (C:=C) (fun i => b i = 0)
    have hb₀ (i : C.pick fun i => b i = 0) : b i.val = 0 := i.property
    generate_open [WLMI.Flag.fitter] using [gen_3.pull p,gen_4.pull p,gen_5.pull p,short_5.pull p,hb₀]
  · have p := Pull.pick (C:=C) (fun i => ¬b i = 0)
    have hb₁ (i : C.pick fun i => ¬b i = 0) : ¬ b i.val = 0 := i.property
    generate_open [WLMI.Flag.fitter] using [gen_3.pull p,gen_4.pull p,allow_4.pull p,
      gen_5.pull p,short_5.pull p,hb₁]

def Records.WLMI.Flag.Families (C : Zone) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] (n J : C → ℕ)
    (f : ∀ i, Flag.Families (K i) (n i) (J i)) : Prop :=
  ∀ (D : Zone) (j : D → C), Pull C D j → ∀ b : D → ℕ, Ix D b → ∀ hb : ∀ i, b i ≤ n (j i),
    Records.WLMI.Flag.Fitter D (fun i => K (j i)) (fun i => kf (j i)) (fun i => kd (j i))
      (fun i => n (j i)) b (fun i => J (j i)) (fun i => f (j i) _ (hb i))

theorem fitters (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] {n J : C → ℕ}
    (hn : ∀ i, 0 < n i) (hj : ∀ i, n i+n i+n i ≤ 2^(J i)) (hp : ∀ i, 0 < J i)
    (em : Ix C n) (en : Allows C n) (eh : Ix C J) (es : Short C J) :
    Records.WLMI.Flag.Families C K n J
      (fun i b hb => Flag.fitter (hn i) (hb.trans (by omega)) (hj i) (hp i)) := by
  intro D j p b eb hb
  exact @Proofs.WLMI.Flag.fitter D (fun i => K (j i)) (fun i => kf (j i)) (fun i => kd (j i))
    (fun i => n (j i)) b (fun i => J (j i)) (fun i => hn (j i)) (fun i => (hb i).trans (by omega))
    (fun i => hj (j i)) (fun i => hp (j i)) (em.pull p) eb ((en.pull p).down hb) (eh.pull p) (es.pull p)

end WLMI.Setup
end

/-! # Compiling the doubling search over quantile parameters -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Flag.planCode (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n J a : C → ℕ) (f : ∀ i, Flag.Families (K i) (n i) (J i)) (r b : C → ℕ)
    (gen_3 : Ix C n) (gen_5 : Ix C a) (short_5 : Short C a)
    (gen_6 : Records.WLMI.Flag.Families C K n J f)
    (gen_7 : Ix C r) (short_7 : Short C r) (gen_8 : Ix C b) :
    Emits C (fun i => tree (Flag.planCode (a i) (f i) (r i) (b i)).program) := by
  apply Makes.doubling (X:=.tree)
    (v:=fun i k x => tree (_root_.WLMI.Flag.planCode (a i) (f i) k x).program) gen_7 short_7 gen_8
  · intro D j p x hx
    generate_open [WLMI.Flag.planCode] using [gen_3.pull p,gen_5.pull p,short_5.pull p,hx]
  intro D j p k hk hs x hx u
  have prev : Emits D (fun i => tree (_root_.WLMI.Flag.planCode (a (j i)) (f (j i))
      (k i) (2*x i)).program) := u.change (fun i => by rw [two_mul])
  let good := fun i => x i < n (j i)
  apply Makes.split (hx.lt (gen_3.pull p))
  · have q := Pull.pick (C:=D) good
    have t (i : D.pick good) : x i.val < n (j i.val) := i.property
    have hF := gen_6 _ _ (p.trans q) _ (hx.pull q) (fun i => (t i).le)
    generate_open [WLMI.Flag.planCode] using [gen_3.pull (p.trans q),gen_5.pull (p.trans q),
      short_5.pull (p.trans q),t,hF,prev.pull q]
  · have q := Pull.pick (C:=D) (fun i => ¬good i)
    have t (i : D.pick fun i => ¬good i) : ¬ x i.val < n (j i.val) := i.property
    generate_open [WLMI.Flag.planCode] using [gen_3.pull (p.trans q),gen_5.pull (p.trans q),
      short_5.pull (p.trans q),t]

end WLMI.Setup
end
