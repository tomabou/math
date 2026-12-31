import NR53.Exchange

/-! Transport F.2 to two bases with different index sets. Colors are
attached to the actual column IDs, before any coordinate change. -/
set_option autoImplicit false
namespace NR53.Blocks
open Finset Module
variable {F I J M E U Z : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J]
  [AddCommGroup M] [Module F M]

def carry (e : J ≃ I) : I ⊕ J ≃ Ax I := (Equiv.refl I).sumCongr e

def side {K : Type} (a : I ⊕ J → K) (k : K) : Set (I ⊕ J) :=
  {x | Sum.elim (fun i => a (Sum.inl i) ≠ k) (fun j => a (Sum.inr j) = k) x}

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem by_range {v : Z → M} {f : I → Z} {g : J → Z}
    (h : LinearIndependent F (v ∘ f)) (inj : Function.Injective g)
    (sub : Set.range g ⊆ Set.range f) :
    LinearIndependent F (v ∘ g) := by
  have hi : Function.Injective f := fun _ _ he => h.injective (congrArg v he)
  exact (linearIndepOn_range_iff inj v).mp
    (((linearIndepOn_range_iff hi v).mpr h).mono sub)

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem on_of_reaches {v : Z → M} {s : Set Z} {f : I → Z}
    (h : LinearIndependent F (v ∘ f)) (sub : s ⊆ Set.range f) :
    LinearIndepOn F v s := by
  have hi : Function.Injective f := fun _ _ he => h.injective (congrArg v he)
  exact ((linearIndepOn_range_iff hi v).mpr h).mono sub

omit [Fintype J] in
theorem transport {a : Ax I → Label (Ax I)} {x : I → M} {y : J → M}
    (e : J ≃ I) (k : Label (Ax I))
    (h : LinearIndependent F (mixed x (y ∘ e.symm) a k)) :
    LinearIndepOn F (Sum.elim x y) (side (a ∘ carry e) k) := by
  let f : ↥(rowSet a k)ᶜ ⊕ ↥(colSet a k) → I ⊕ J :=
    Sum.map Subtype.val (e.symm ∘ Subtype.val)
  have he : mixed x (y ∘ e.symm) a k = Sum.elim x y ∘ f := by
    funext q
    cases q <;> rfl
  rw [he] at h
  apply on_of_reaches h
  rintro (i|j) hq
  · change a (Sum.inl i) ≠ k at hq
    have hi : i ∈ (rowSet a k)ᶜ := mem_compl.mpr
      (fun t => hq ((in_fiber (a := a ∘ Sum.inl) (x := i)).mp t))
    exact ⟨Sum.inl ⟨i,hi⟩,rfl⟩
  · change a (Sum.inr (e j)) = k at hq
    have hj : e j ∈ colSet a k := (in_fiber (a := a ∘ Sum.inr) (x := e j)).mpr hq
    exact ⟨Sum.inr ⟨e j,hj⟩,congrArg Sum.inr (e.symm_apply_apply j)⟩

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- The label of a vector present in both bases agrees on its two sides:
otherwise a single legal exchange would contain that vector twice. -/
theorem common_color {K : Type} {a : I ⊕ J → K} {x : I → M} {y : J → M}
    (h : ∀ k, LinearIndepOn F (Sum.elim x y) (side a k))
    {i : I} {j : J} (e : x i = y j) : a (Sum.inl i) = a (Sum.inr j) := by
  by_contra hn
  let k := a (Sum.inr j)
  let l : ↥(side a k) := ⟨Sum.inl i,hn⟩
  let r : ↥(side a k) := ⟨Sum.inr j,rfl⟩
  have li : LinearIndependent F ((Sum.elim x y) ∘ (Subtype.val : ↥(side a k) → I ⊕ J)) := h k
  have ne : l ≠ r := by intro he; have := congrArg Subtype.val he; contradiction
  exact ne (li.injective e)

theorem two_bases [Fintype E] [Fintype U] [FiniteDimensional F M]
    {x : I → M} {y : J → M}
    (hx : LinearIndependent F x) (hy : LinearIndependent F y)
    (dim : Fintype.card I = finrank F M) (size : Fintype.card J = Fintype.card I)
    (P : (E × Bool) ⊕ U ≃ I ⊕ J) :
    ∃ a : I ⊕ J → Label (Ax I),
      (∀ e, a (P (Sum.inl (e,false))) = a (P (Sum.inl (e,true)))) ∧
      (∀ k, (fiber (fun u => a (P (Sum.inr u))) k).card ≤ 2) ∧
      (∀ k, LinearIndepOn F (Sum.elim x y) (side a k)) := by
  let e := Fintype.equivOfCardEq size
  let b := Basis.mk hx (hx.span_eq_top_of_card_eq_finrank' dim).ge
  obtain ⟨a,hp,_,hs,hl⟩ := split_exchange b (hy.comp e.symm e.symm.injective)
    (P.trans (carry e))
  refine ⟨a ∘ carry e,hp,fun k => ?_,fun k => ?_⟩
  · exact (hs k).elim (fun he => he.le.trans (by decide)) Eq.le
  · apply transport e k
    simpa only [b,Basis.coe_mk] using hl k

end NR53.Blocks
