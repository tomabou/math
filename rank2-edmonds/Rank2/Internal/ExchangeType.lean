import Rank2.Internal.ExchangeGraph

/-! Replacing one representative leaves enough of a prime graph to
recognize either defect pattern. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

theorem off_side (hp : Naji.Prime (Edge W)) (hs : Half W) (i t : Fin m) :
    ∃ x y, x ≠ t ∧ y ≠ t ∧ Far W x y ∧ (Positive W x ↔ Positive W i) := by
  have ex : ∃ x, x ≠ t ∧ (Positive W x ↔ Positive W i) := by
    by_cases hi : i = t
    · subst i
      obtain ⟨j,e⟩ := hp.has t
      obtain ⟨x,_,hx,f⟩ := hp.other j t (hp.ne e).symm
      exact ⟨x,hx,Pulse.same_side hs (hp.symm f) e⟩
    exact ⟨i,hi,Iff.rfl⟩
  obtain ⟨x,hxt,hxi⟩ := ex
  by_contra hh
  have hy (k) (e : Edge W x k) (l) (f : Edge W k l) : l = x ∨ l = t := by
    by_cases g : l = x
    · exact .inl g
    exact .inr (by
      by_contra h
      exact hh ⟨x,l,hxt,h,⟨Ne.symm g,Pulse.independent hs e (hp.symm f)⟩,hxi⟩)
  have ht (k) (e : Edge W x k) : Edge W k t := by
    obtain ⟨l,_,hl,f⟩ := hp.other k x (hp.ne e).symm
    rw [←(hy k e l f).resolve_left hl]
    exact f
  obtain ⟨j,e⟩ := hp.has x
  obtain ⟨k,_,hkj,f⟩ := hp.other x j (hp.ne e)
  apply hp.twin hkj
  intro l _ _
  constructor
  · intro g
    rcases hy k f l g with rfl|rfl
    · exact hp.symm e
    · exact ht _ e
  intro g
  rcases hy j e l g with rfl|rfl
  · exact hp.symm f
  · exact ht _ f

theorem off_positive (hp : Naji.Prime (Edge W)) (hs : Half W) (t : Fin m) :
    ∃ i j, i ≠ t ∧ j ≠ t ∧ Far W i j ∧ gap W i j ≠ 0 := by
  obtain ⟨k,hk⟩ := Pulse.half_positive hp hs
  obtain ⟨i,j,hi,hj,hn,h⟩ := off_side hp hs k t
  exact ⟨i,j,hi,hj,hn,hs.on hn (h.mpr hk)⟩

theorem off_negative (hp : Naji.Prime (Edge W)) (hs : Half W) (t : Fin m) :
    ∃ i j, i ≠ t ∧ j ≠ t ∧ Far W i j ∧ gap W i j = 0 := by
  obtain ⟨k,hk⟩ := Pulse.half_positive hp hs
  obtain ⟨l,e⟩ := hp.has k
  obtain ⟨i,j,hi,hj,hn,h⟩ := off_side hp hs l t
  exact ⟨i,j,hi,hj,hn,by
    by_contra g; exact (hs.separated e).mp hk (h.mp ⟨j,g⟩)⟩

theorem marked (hw : Rigid W) (t : Fin m) :
    ∃ i j, i ≠ t ∧ j ≠ t ∧ Far W i j ∧ gap W i j ≠ 0 := by
  rcases hw.kind with hf|hs
  · obtain ⟨i,j,hi,hj,hn⟩ := off_far hw.prime t
    exact ⟨i,j,hi,hj,hn,hf hn⟩
  exact off_positive hw.prime hs t

structure Match (W Z : Cells m K) (t : Fin m) : Prop where
  old : Rigid W
  new : Silent Z (Support.all m)
  same : Edge Z = Edge W
  fixed : ∀ ⦃i j⦄, i ≠ t → j ≠ t → Z i j = W i j

namespace Match
variable (h : Match W Z t)
include h

theorem gap_fixed (hi : i ≠ t) (hj : j ≠ t) : gap Z i j = gap W i j := by
  rw [gap,R,P,h.fixed hi hj,h.fixed hj hi]; rfl

theorem H_fixed (hi : i ≠ t) (hj : j ≠ t) : H Z i j = H W i j := by
  rw [H,h.fixed hi hj]; rfl

theorem edge (e : Edge W i j) : Edge Z i j := by rw [h.same]; exact e

theorem far (e : Far W i j) : Far Z i j := by rw [Pulse.far_eq h.same]; exact e

theorem no (e : H W i j = 0) : H Z i j = 0 := by
  by_contra he
  change Edge Z i j at he
  rw [h.same] at he; exact he e

theorem rigid : Rigid Z := by
  refine ⟨h.new,by rw [h.same]; exact h.old.prime,?_⟩
  obtain ⟨i,j,hi,hj,_,he⟩ := marked h.old t
  intro hz
  exact he ((h.gap_fixed hi hj).symm.trans (hz i j))

theorem symm : Match Z W t :=
  ⟨h.rigid,h.old.silent,h.same.symm,fun _ _ ha hb => (h.fixed ha hb).symm⟩

theorem not_both (hf : Full W) (hs : Half Z) : False := by
  obtain ⟨i,j,hi,hj,hn,he⟩ := off_negative h.rigid.prime hs t
  exact hf (h.symm.far hn) ((h.gap_fixed hi hj).symm.trans he)

theorem full (hf : Full W) : Full Z := h.rigid.kind.resolve_right (h.not_both hf)

theorem half (hs : Half W) : Half Z :=
  h.rigid.kind.resolve_left (fun hf => h.symm.not_both hf hs)

theorem colors (hs : Half W) : Positive Z = Positive W := by
  obtain ⟨i,j,hi,hj,_,he⟩ := off_positive h.old.prime hs t
  have hi' : Positive Z i := ⟨j,by rw [h.gap_fixed hi hj]; exact he⟩
  ext l
  refine Rank2.Prime.edge_induct h.old.prime (u := fun k => Positive Z k ↔ Positive W k) ?_
    (i := i) (iff_of_true hi' ⟨j,he⟩) l
  intro x y e eq
  rw [(h.half hs).separated (h.edge (h.old.prime.symm e)),
    hs.separated (h.old.prime.symm e),eq]

end Match
end Rank2.Internal.Exchange
