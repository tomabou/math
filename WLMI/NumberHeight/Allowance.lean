import WLMI.NumberHeight.Plan
import WLMI.ThreadBits.StartFee

/-! # Polynomial evaluation cost with fixed formula shape and arbitrary admissible tile -/
noncomputable section
set_option maxHeartbeats 125000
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

def allowance (d b a : ℕ) :=
  max a (max (b + d*(1*(b+1))*(a+b+1))
    (max (rise (placeDepth d) b) (max (rise (undoDepth d) b) (rise (configDepth d) b))))

theorem allowance_poly (d : ℕ) {f : ℕ → ℕ} (hf : ThreadBits.Poly f) :
    ThreadBits.Poly (fun i => allowance d i (f i)) := by
  let unit := ThreadBits.Poly.const 1
  have idn := ThreadBits.Poly.id
  have size := (ThreadBits.Poly.const d).mul (unit.mul (idn.add unit))
  have price := idn.add (size.mul ((hf.add idn).add unit))
  have exp (t : ℕ) : ThreadBits.Poly (rise t) := (ThreadBits.Poly.const (2^t)).mul idn
  exact hf.sup (price.sup ((exp (placeDepth d)).sup
    ((exp (undoDepth d)).sup (exp (configDepth d)))))

theorem allows (d b a : ℕ) : a ≤ allowance d b a := le_max_left ..

theorem make_plan (ok : Prepared hn P m n w z₀ d R i j v)
    (h : 1 ≤ b) (hd : d ≤ b) (hp : P ≤ b) (hm : m ≤ b) (hl : n ≤ b) (hw : w ≤ b)
    (hN : N ≤ b) (hg : C.g.loss ≤ b) (hc : c ≤ b) (hc' : RecipeHeight C.g v a) :
    Plan C hn P m n w z₀ d R i j a b c (allowance d b a) v := by
  have hb : b ≤ 2^b := Nat.lt_two_pow_self.le
  have s : max (b + d*(1*(b+1))*(a+b+1)) (max (rise (placeDepth d) b)
      (max (rise (undoDepth d) b) (rise (configDepth d) b))) ≤ allowance d b a :=
    le_max_right ..
  obtain ⟨ht,hs⟩ := max_le_iff.mp s
  obtain ⟨hs,hr⟩ := max_le_iff.mp hs

  refine ⟨ok,⟨h,hd.trans hb,hs,(max_le_iff.mp hr).1,(max_le_iff.mp hr).2⟩,hp.trans hb,
    hm.trans hb,hl.trans hb,hw.trans hb,hN.trans hb,hc',allows ..,?_⟩
  refine le_trans ?_ ht
  unfold mapCost
  gcongr

end WLMI.ThreadBits.Indexing
