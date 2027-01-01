import WLMI.NumberHeight.Programs
import WLMI.NumberHeight.Allowance
import WLMI.ThreadBits.Origin

/-! # A polynomial charge for every product of the catalog selected by the dimension compiler -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false
variable {H M S w z₀ x₀ y₀ : ℕ}
open ProductBits (RecipeHeight RecipeCells Entries mapCost)
variable {hn : 0 < N} {v : Recipe K N} {c : ℕ}

open NumberHeight (Size Fits Stored Contains)
open _root_.WLMI.Flag (Alphabet letter)
variable {s : Alphabet K l}

theorem catalog {F : Factory} {f : ℕ → ℕ} (G : Generated F f)
    (D : Numbers C) (s : Weave.Good K l)
    (h : 1 ≤ i) (hd : d ≤ i) (ha : a ≤ i) (hb : b ≤ i) (hg : C.g.loss ≤ i)
    (hs : Letters C.g (letter s.val) i) :
    CatalogBound F d a b (allowance d i (f i)) C s := by
  intro m n w t u P hp hl e hm hn hw ht hu hP hN
  obtain ⟨a₁,a₂⟩ := G C D.laws hl s.val (ht.trans ha) (hN.trans ha) hg hs
  have B := make_plan (e K s) h hd (hP.trans ha) (hm.trans ha) (hn.trans ha)
    (hw.trans ha) (hN.trans ha) hg hb a₂
  exact products D hp hl e B ((hu.trans ha).trans Nat.lt_two_pow_self.le)
    (C.mono a₁ (allows ..))

theorem extend_letters (e : i ≤ j) (h : Letters C.g (letter s) i) :
    Letters C.g (letter s) j := by
  obtain ⟨z,hz,hb,ht⟩ := h
  exact ⟨z,hz,C.g.mono e hb,fun p => C.g.mono e (ht p)⟩

open Epilogue

theorem supply {R : Resources} {v : ℕ → ℕ} (h : Sourced R) (hv : ThreadBits.Poly v) :
    ∃ f, ThreadBits.Poly f ∧ ∀ {K : Type} [Field K] [DecidableEq K] (C : Machine K),
      Numbers C → ∀ {r n i : ℕ}, Domain r n → Dummy.size r n ≤ i → 1 ≤ i →
      C.g.loss ≤ i → ∀ (s : Weave.Good K (width R.N n)), Letters C.g (letter s.val) i →
        Mixed.Stock C s (v i) (f i) (Setup.stock R n) := by
  obtain ⟨F,d,a,ha,h⟩ := h
  obtain ⟨g,hg,G⟩ := search F
  let u : ℕ → ℕ := fun i => i+d+a i+v i
  have hu : ThreadBits.Poly u := ((ThreadBits.Poly.id.add (.const d)).add ha).add hv
  have he (i) : i ≤ u i := by unfold u; omega
  refine ⟨_,NumberHeight.chain hu (allowance_poly d hg) he,?_⟩
  intro K _ _ C D r n i hr hn hi hc s hs
  apply h hr hn hi C s
  exact catalog G D s (hi.trans (he i)) (by unfold u; omega) (by unfold u; omega)
    (by unfold u; omega) (hc.trans (he i)) (extend_letters (he i) hs)

end WLMI.ThreadBits.Indexing
