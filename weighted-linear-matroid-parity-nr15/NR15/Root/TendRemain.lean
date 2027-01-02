import NR15.Root.TendSame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

variable {D D' R' V' : Finset ℕ}
    (a₀ : Remaining B k A T U V e D Y)
    (f₀' : File B k ρ A U R V e)

include a₀ f₀'

theorem Remaining.fits (g : T ⊆ W) (c : i ∈ D) :
    Fits B k A U W V e (Y i) := by
  have q : Y i ⊆ pending D Y := fun _ m => mem_biUnion.mpr ⟨_,c,m⟩
  have s := union_subset_union (Subset.refl A) q
  refine ⟨a₀.yard.sub s (full_union f₀'.yard.all (a₀.part _ c)),
    a₀.free.mono_left s,a₀.off _ c,q.trans (subset_union_right.trans (a₀.space.trans g)),
    fun _ m _ t _ p => a₀.hidden _ m _ t _ (q p)⟩

theorem Remaining.next (d : D = insert i D') (n : i ∉ D')
    (p : File B k ρ (A ∪ Y i) U R' V' e')
    (s : Successor k ((Y i).card/2) R V V' e e') :
    Remaining B k (A ∪ Y i) T U V' e' D' Y := by
  have u : i ∈ D := d.symm ▸ mem_insert_self ..
  have q : D' ⊆ D := by rw [d];exact subset_insert ..
  have z : A ∪ Y i ∪ pending D' Y = A ∪ pending D Y := by
    rw [d,pending,pending,biUnion_insert,union_assoc]
  refine ⟨z.symm ▸ a₀.yard,z.symm ▸ a₀.space,z.symm ▸ a₀.free,fun _ m => a₀.part _ (q m),
    fun l m => disjoint_union_left.mpr ⟨a₀.off _ (q m),
      a₀.separate _ u _ (q m) (fun h => n (h.symm ▸ m))⟩,
    fun _ m _ r => a₀.separate _ (q m) _ (q r),fun _ m _ r => a₀.absent _ (q m) _ (q r),?_⟩
  intro j m x h l a
  obtain ⟨r,b,y⟩ := mem_biUnion.mp a
  by_cases z : Disjoint A (e' j).area
  · have o : On (Y i) x := h.1.mono ((p.contains (p.sub m)).trans
      (fun _ v => (mem_union.mp (p.bounded _ m v)).resolve_left (fun t =>
        disjoint_left.mp z t v)))
    apply Finset.sum_eq_zero
    intro w _
    change B l w * x w = 0
    by_cases k₁ : w ∈ Y i
    · rw [a₀.absent _ (q b) _ u (fun h => n (h ▸ b)) _ y _ k₁,zero_mul]
    rw [o _ k₁,mul_zero]
  obtain ⟨c,g,t⟩ := not_disjoint_iff.mp z
  obtain ⟨v,b₁,r₁⟩ := f₀'.covered _ g
  have b₂ := s.sub b₁
  have e₀ := s.fixed _ (f₀'.sub b₁)
  have area : (e' j).area = (e' v).area :=
    (p.equalArea (p.sub m) (p.sub b₂)).resolve_left fun d =>
      disjoint_left.mp d t (by rw [e₀];exact r₁)
  have same₀ : (e' j).region = (e' v).region := by
    rcases p.same (p.sub m) (p.sub b₂) area with e|e
    · rw [e]
    exact e.2.2
  have u := same (p.valid _ m) (p.valid _ b₂) same₀ h
  rw [e₀] at u
  exact a₀.hidden _ b₁ _ u _ (mem_biUnion.mpr ⟨_,q b,y⟩)

end NR15.Root.Tend
