import WLMI.Generator.StageGoals
import WLMI.Generator.Weights.StageLongSolve

/-!
# One choice of the fixed formulas and the program for preparing the input

The four fixed-size families do not depend on the dimensions. The varying
rectangular products use the catalog whose search and evaluation costs
were proved above.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (draw world World)
open LV WLMI.Uniform Epilogue Skin.Final Border Flag.Tiers
variable {C E : Zone} {r n t d a b l m : C → ℕ}

def stock (R : Resources) (n : ℕ) :
    Menu.Stock (Epilogue.width R.N n) (scaleLog R.N n) ((scaleLog R.N n)^R.D) :=
  R.thin (scaleLog R.N n) (by unfold scaleLog; omega)
    (by unfold Epilogue.width samples; omega)

def Equipped (R : Resources) :=
  ∀ (C : Zone) (n : C → ℕ),
    Offer.Available C (fun i => Epilogue.width R.N (n i)) (fun i => scaleLog R.N (n i))
      (fun i => (scaleLog R.N (n i))^R.D) (fun i => stock R (n i))

theorem equip : ∃ R : Resources, Equipped R := by
  obtain ⟨R⟩ := resources
  obtain ⟨A⟩ := Offer.catalog
  refine ⟨⟨R.f,R.w,R.m,R.q,A.exponent,A.floor,fun _ h _ e => A.get h e⟩,?_⟩
  intro C n
  exact A.generates C (fun i => scaleLog A.floor (n i)) (fun i => Epilogue.width A.floor (n i))
    (fun _ => by unfold scaleLog; omega) (fun _ => by unfold Epilogue.width samples; omega)

def quota (r n : ℕ) := if n ≤ r^6 then max 1 n * max 1 r else 1

structure Request (C : Zone) (r n : C → ℕ) : Prop where
  clean : Clean C
  rows : Ix C r
  cols : Ix C n
  room : Allows C (fun i => quota (r i) (n i))

namespace Request
variable (g : Request C r n)
include g

theorem pick (q : C → Prop) :
    Request (C.pick q) (fun i => r i.val) (fun i => n i.val) :=
  ⟨g.clean.pick q,g.rows.pull (Pull.pick q),g.cols.pull (Pull.pick q),g.room.pull (Pull.pick q)⟩

theorem square (h : ∀ i, n i ≤ r i) : Request C n n := by
  refine ⟨g.clean,g.cols,g.cols,g.room.down fun i => ?_⟩
  have hn : n i ≤ n i^6 := Nat.le_self_pow (by decide) _
  have hr : n i ≤ r i^6 := hn.trans (Nat.pow_le_pow_left (h i) _)
  simp only [quota,ite_eq_left hn,ite_eq_left hr]
  exact Nat.mul_le_mul_left _ (max_le_max_left _ (h i))

theorem widths (h : ∀ i, Domain (r i) (n i)) :
    Allows C (fun i => Skin.Long.buffer (rank (r i))*(Dummy.size (r i) (n i)+1)) := by
  refine (g.room.mul (Short.const ((16*578)*579))).down fun i => ?_
  have H := h i
  have hr := H.pos
  have hn := H.len
  have hb := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Skin.Long.ceiling H.extended.1)
  have hs := Dummy.size_le H.fit
  simp only [quota,ite_eq_left H.high,max_eq_right (show 1 ≤ r i from hr),max_eq_right (show 1 ≤ n i from hn)]
  refine (Nat.mul_le_mul hb (show Dummy.size (r i) (n i)+1 ≤ 579*n i by omega)).trans_eq ?_
  unfold rank
  ring

theorem layout {R : Resources} (e : Equipped R) (h : ∀ i, Domain (r i) (n i)) :
    Layout C (fun i => Dummy.size (r i) (n i)) (fun i => rank (r i)) (fun i => side (r i))
      (fun i => height (n i)) (fun i => scaleLog R.N (n i)) (fun i => stock R (n i)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,g.widths h,e C n⟩
  all_goals generate_from [g.rows,g.cols]

end Request

end WLMI.Setup
end

/-! # Recovering the candidate program together with the proof of its generation cost -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (draw world World)
open LV WLMI.Uniform Epilogue Skin.Final Border Flag.Tiers
variable {C E : Zone} {r n t d a b l m : C → ℕ}

def book (R : Resources) {r n : ℕ} (h : Domain r n) (hg : Thick r n) :
    Book r (Dummy.size r n) (Epilogue.width R.N n) (loss R.N r n)
      (budget R.initial R.degree n r) :=
  ⟨(R.uniform_candidate h hg).val,(R.uniform_candidate h hg).property⟩

theorem limitWhole (n r u J L B t : C → ℕ) (D k : ℕ)
    (p : ∀ i, Skin.Long.Whole (n i) (r i) (u i) (J i) (L i) (B i) D k)
    (ht : ∀ i, n i * Skin.Long.budget (B i) (u i) D k ≤ t i)
    (g : Records.WLMI.Skin.Long.Whole C n r u J L B (fun _ => D) (fun _ => k) p) :
    Records.WLMI.Skin.Split.CallBound C n r (fun i => samples (L i))
      (fun i => Skin.Long.plan (J i) (L i) k) (fun _ => none) t
      (fun i => Skin.Long.risk (J i) (L i) k) t
      (fun i => Skin.Split.CallBound.weaken (p i) (ht i) le_rfl (ht i)) :=
  g

namespace Request
variable (g : Request C r n) {R : Resources} (e : Equipped R)
    (h : ∀ i, Domain (r i) (n i)) (hg : ∀ i, Thick (r i) (n i))
include g e

theorem package :
    Records.WLMI.Skin.Split.CallBound C (fun i => Dummy.size (r i) (n i))
      (fun i => rank (r i)) (fun i => Epilogue.width R.N (n i))
      (fun i => Skin.Long.plan (height (n i)) (scaleLog R.N (n i)) 100) (fun _ => none)
      (fun i => budget R.bound R.degree (n i) (r i))
      (fun i => Skin.Long.risk (height (n i)) (scaleLog R.N (n i)) 100)
      (fun i => budget R.bound R.degree (n i) (r i))
      (fun i => R.package (h i) (hg i)) := by
  have a := (g.layout e h).solve (fun i => R.rates (h i))
    (fun i => (h i).region (hg i) R.N) (by decide : 100 ≤ 100) (fun i => (h i).size)
  unfold Epilogue.Resources.package
  exact limitWhole (fun i => Dummy.size (r i) (n i)) (fun i => rank (r i)) (fun i => side (r i))
    (fun i => height (n i)) (fun i => scaleLog R.N (n i)) (fun i => R.basis (r i))
    (fun i => budget R.bound R.degree (n i) (r i)) R.D 100
    (fun i => (R.rates (h i)).solve ((h i).region (hg i) R.N) (stock R (n i)) (by decide : 100 ≤ 100)
      (h i).size) (fun i => R.raw (h i)) a

theorem candidate :
    Records.WLMI.Uniform.Book C r (fun i => Dummy.size (r i) (n i))
      (fun i => Epilogue.width R.N (n i)) (fun i => loss R.N (r i) (n i))
      (fun i => budget R.initial R.degree (n i) (r i))
      (fun i => book R (h i) (hg i)) := by
  have T := Proofs.WLMI.Skin.Final.startKit C r R.q (fun _ => reference.El)
    (fun _ => reference.scalar) (fun _ => reference.zeroTest)
    (fun i => (h i).pos) n g.rows g.cols
  have x := g.layout e h
  have w : Ix C (fun i => Epilogue.width R.N (n i)) := by generate_from [g.cols]
  let V := fun i => R.package (h i) (hg i)
  have A := Proofs.WLMI.Skin.Final.submitOne C (fun _ => reference.El)
    (fun _ => reference.scalar) (fun _ => reference.zeroTest)
    _ r _ _ _ _ _ _ (fun i => startKit (K:=reference.El) R.q (h i).pos (n i))
    (fun i => by unfold rank; omega : ∀ i, r i ≤ rank (r i))
    (fun i => (V i).program reference) (fun i => ((V i).cert reference).1)
    (fun i => ((V i).cert reference).2) x.size g.rows x.rank w T (g.package e h hg)
  exact ⟨g.clean,A.1⟩

end Request

end WLMI.Setup
end
