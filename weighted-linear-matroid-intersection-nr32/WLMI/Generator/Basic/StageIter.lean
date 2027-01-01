import WLMI.Generator.Search.StageThree

/-! # Compiling a loop that can return early, with the entire tape paid for -/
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

theorem Proofs.WLMI.LV.Jet.iterate (C : Zone) (K X : C → Type) [_kf : ∀ i, Field (K i)]
    [_kd : ∀ i, DecidableEq (K i)] (a : C → ℕ) (c : ∀ i, X i → Bool)
    (A : ∀ i, Build (K i) (c i) (a i)) (p : ∀ i, Jet (K i) (X i) (X i)) (k : C → ℕ)
    (gen_6 : Emits C (fun i => tree (A i).program))
    (gen_7 : Launch C (fun i => draw (p i).tape) (fun i => tree (p i).body))
    (gen_8 : Ix C k) (allow_8 : Allows C k) :
    Launch C (fun i => draw (Jet.iterate (A i) (p i) (k i)).tape)
      (fun i => tree (Jet.iterate (A i) (p i) (k i)).body) := by
  apply Launch.separate
  refine Makes.repeatWith (Y:=.draw ⊠ₛ .tree) (v:=fun i t =>
    (draw (_root_.WLMI.LV.Jet.iterate (A i) (p i) t).tape,
      tree (_root_.WLMI.LV.Jet.iterate (A i) (p i) t).body))
    gen_8.run allow_8 ?_ (Makes.pair gen_6 gen_7.bundle) ?_
  · exact Makes.pair Coins.empty (Emits.seq (Emits.leaf .fst) (Emits.leaf .copy))
  intro D j t cap u
  have hp : Launch D (fun i => draw (p (j i)).tape) (fun i => tree (p (j i)).body) :=
    Launch.separate cap.snd
  have hA : Emits D (fun i => tree (A (j i)).program) := cap.fst
  let op := fun i => _root_.WLMI.LV.Jet.iterate (A (j i)) (p (j i)) (t i)
  have hu : Launch D (fun i => draw (op i).tape) (fun i => tree (op i).body) :=
    Launch.separate u
  have hv : Launch D
      (fun i => draw (_root_.WLMI.LV.Jet.branch (A (j i))
        (_root_.WLMI.LV.Jet.plain (Build.atom .copy)) ((p (j i)).link (op i))).tape)
      (fun i => tree (_root_.WLMI.LV.Jet.branch (A (j i))
        (_root_.WLMI.LV.Jet.plain (Build.atom .copy)) ((p (j i)).link (op i))).body) := by
    generate_from [hp,hA,hu]
  exact hv.bundle.change fun i => congrArg (fun z : Jet (K (j i)) (X (j i)) (X (j i)) =>
    (draw z.tape,tree z.body)) (_root_.WLMI.LV.Jet.iterate.eq_2 _ _ _).symm

end WLMI.Setup
