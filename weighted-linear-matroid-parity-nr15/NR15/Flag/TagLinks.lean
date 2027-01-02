import NR15.Flag.TagCost

/-! Lift a numerical list of selected arms to their immutable
label nodes. The ordinary rank-one step selects at most one
arm from each input ledger. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b c : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}
variable {x y z : Frames} {v : Mark} {t u : Array} {w : Ids}

def links (w : Ids) (q : Mem ℕ) : Ids := (w.1,tab 0 w.1 (q ∘ w.2))

variable {I : Type} [DecidableEq I] {X : Finset I} {e : I → ℕ}
  {D : I → Finset ℕ} {K : I → ℕ} {q : Mem ℕ}
  (g : Stack.Lists w (X.image e)) (p : Function.Injective e)

include g p in
theorem lifted {Y : Type} [Inhabited Y] (f : I → Y) :
    ∃ h : ℕ → Y, ∀ i ∈ X, ∀ j < w.1, w.2 j = e i → h j = f i := by
  let h j := if b : ∃ i, w.2 j = e i then f (Classical.choose b) else default
  refine ⟨h,fun i _ j _ r => ?_⟩
  have v : ∃ i, w.2 j = e i := ⟨_,r⟩
  rw [show h j = f (Classical.choose v) from dite_eq_left v]
  exact congrArg f (p ((Classical.choose_spec v).symm.trans r))

include g p
theorem charged {h : ℕ → ℕ}
    (u : ∀ i ∈ X, ∀ j < w.1, w.2 j = e i → h j = K i) :
    ∑ j ∈ range w.1, h j = ∑ i ∈ X, K i := by
  let f (i) (b : i ∈ X) := Classical.choose (g.exists (mem_image_of_mem e b))
  have t i b : f i b < w.1 ∧ w.2 (f i b) = e i :=
    Classical.choose_spec (g.exists (mem_image_of_mem e b))
  symm
  apply sum_bij f
  · exact fun i b => mem_range.mpr (t i b).1
  · intro i b j c m
    exact p ((t i b).2.symm.trans ((congrArg w.2 m).trans (t j c).2))
  · intro j b
    obtain ⟨i,r,m⟩ := mem_image.mp (g.get (mem_range.mp b))
    exact ⟨i,r,g.inj (mem_range.mpr (t i r).1) b ((t i r).2.trans m)⟩
  exact fun i b => (u _ b _ (t i b).1 (t i b).2).symm

end NR15.Flag.TagTree
