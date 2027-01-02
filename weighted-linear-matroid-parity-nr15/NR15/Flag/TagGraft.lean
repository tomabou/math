import NR15.Flag.TagLinks

/-! Lift the union of printed tags and the certified tree-size
upper bound along the same sparse enumeration of arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b c : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}
variable {x y z : Frames} {v : Mark} {t u : Array} {w : Ids}
variable {I : Type} [DecidableEq I] {X : Finset I} {e : I → ℕ}
  {D : I → Finset ℕ} {K : I → ℕ} {q : Mem ℕ}
  (g : Stack.Lists w (X.image e)) (p : Function.Injective e)

include g p

theorem gathered {h : ℕ → Finset ℕ}
    (u : ∀ i ∈ X, ∀ j < w.1, w.2 j = e i → h j = D i) :
    (range w.1).biUnion h = X.biUnion D := by
  ext l
  constructor
  · intro r
    obtain ⟨j,v,y⟩ := mem_biUnion.mp r
    obtain ⟨i,b,k⟩ := mem_image.mp (g.get (mem_range.mp v))
    exact mem_biUnion.mpr ⟨i,b,(u _ b _ (mem_range.mp v) k.symm) ▸ y⟩
  intro r
  obtain ⟨i,b,y⟩ := mem_biUnion.mp r
  obtain ⟨j,v,k⟩ := g.exists (mem_image_of_mem e b)
  exact mem_biUnion.mpr ⟨j,mem_range.mpr v,(u _ b _ v k).symm ▸ y⟩

theorem graft (h : t a = branch (links w q)) (d : a < n)
    (yes : ∀ i ∈ X, Valid t n (q (e i)) (D i) (K i)) :
    Valid t n a (X.biUnion D) (2 + ∑ i ∈ X, K i) := by
  obtain ⟨r,u⟩ := lifted g p D
  obtain ⟨k,y⟩ := lifted g p K
  rw [← gathered g p u,← charged g p y]
  apply Valid.branch h d (D:=r) (K:=k)
  intro j b
  obtain ⟨i,v,c⟩ := mem_image.mp (g.get b)
  change j < w.1 at b
  change Valid t n (tab 0 w.1 (q ∘ w.2) j) _ _
  rw [tab_in _ _ b,u i v j b c.symm,y i v j b c.symm,Function.comp_apply,← c]
  exact yes i v

end NR15.Flag.TagTree
