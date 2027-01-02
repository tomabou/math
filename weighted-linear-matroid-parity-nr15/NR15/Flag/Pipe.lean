import NR15.Flag.BundleFlow
import NR15.Flag.ScriptOne

/-! A one-directional transfer between packet arms. The checkpoints
`h` and `d` separate a stage's fresh inputs and fresh outputs.
All witnesses here are purely logical. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pipe
open NR53 NR15.Run Finset Numerical Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m s t q i j k a b r : ℕ} {u : Bool}
    {A : Mem (Act F)} {U V : Mem Packet} {h d w : ℕ → ℕ}
    {Z : ℕ → Finset ℕ} {X : Track F}


structure Coherent (u : Bool) (n : ℕ) (A : Mem (Act F)) (U V : Mem Packet)
    (h d w : ℕ → ℕ) (Z : ℕ → Finset ℕ) : Prop where
  flow : ∀ t < n, Flow (U t) (V t) u (d t) (A t)
  charge : ∀ t < n, Charge (V t) u (d t) (A t) (w t)
  rising : ∀ s t, s < t → t < n → d s ≤ h t
  order : ∀ t < n, h t ≤ d t
  old : ∀ t < n, ∀ i j, located (U t) u i j → i < h t →
    0 < t ∧ located (V (t-1)) u i j
  new : ∀ t < n, ∀ i j, located (U t) u i j → h t ≤ i → i ∈ Z t

variable (p : Coherent u n A U V h d w Z)
    (segment : a + X.1 ≤ n) (align : ∀ t < X.1, X.2 t = A (a+t))

include p
theorem past (t : ℕ) (b : t < n) (r : Script.marked (A t) i) (e : i < h t) :
    0 < t ∧ i ∈ pool (V (t-1)) u := by
  obtain ⟨j,q⟩ := mem_pool.mp ((p.flow _ b).before i r)
  obtain ⟨f,l⟩ := p.old _ b _ _ q e
  exact ⟨f,mem_pool.mpr ⟨j,l⟩⟩

theorem shared (t : ℕ) (b : t+1 < n) (v : Script.marked (A t) i) (r : Script.marked (A (t+1)) i) :
    ∃ k, located (U (t+1)) u i k ∧ located (V t) u i k := by
  have e := ((p.flow t (by omega)).after _ v).2.trans_le (p.rising t _ (by omega) b)
  obtain ⟨k,q⟩ := mem_pool.mp ((p.flow _ b).before i r)
  exact ⟨k,q,(p.old _ b _ _ q e).2⟩

theorem stable (t : ℕ) (b : t+1 < n) (c : Script.marked (A (t+1)) i) (e : Script.marked (A (t+1)) j)
    (v : ahead (A t) i j) (inj : ∀ l < n, Set.InjOn (name (V l)) (range (Bundle.count (V l)))) :
    ahead (A (t+1)) i j := by
  have f := p.flow t (by omega)
  obtain ⟨l,k,h,g,r⟩ := v
  obtain ⟨a,v₀,m⟩ := shared p t b (f.listed.active h) c
  obtain ⟨a',v₁,o⟩ := shared p t b (f.listed.active g) e
  obtain ⟨l',k',h',g',r'⟩ := f.exit i j ⟨_,_,h,g,r⟩
  apply (p.flow _ b).enter _ _ c e
  refine ⟨a,a',v₀,v₁,?_⟩
  have y := inj t (by omega)
  rw [y (mem_range.mpr m.1) (mem_range.mpr h'.1) (m.2.2.trans h'.2.2.symm),
      y (mem_range.mpr o.1) (mem_range.mpr g'.1) (o.2.2.trans g'.2.2.symm)]
  exact r'

end NR15.Flag.Ordered.Pipe
