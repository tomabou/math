import GeneralMatching.Assign.Basic
import Mathlib.Data.Finset.Powerset

/-! 一つの交換補題で最大・最小双方の未使用数に対する切断を得る。 -/
namespace GM.Assign
open Finset
noncomputable section

variable {A B H J X : Nodes} {R : Link} {f : ℕ → ℕ}

structure Movable (A B H : Nodes) (R : Link) (f : ℕ → ℕ) (X : Nodes) : Prop where
  inside : X ⊆ B \ H
  start : vacant A B f \ H ⊆ X
  move : ∀ b ∈ X, ∃ g, Assign A B R g ∧ b ∈ vacant A B g ∧
    vacant A B f ∩ H ⊆ vacant A B g ∧ ∀ i ∈ A, f i ∉ X → g i = f i

theorem greatest (ok : ∃ f, Assign A B R f) (H : Nodes) :
    ∃ f, Assign A B R f ∧ ∀ g, Assign A B R g →
      (vacant A B g ∩ H).card ≤ (vacant A B f ∩ H).card := by
  classical
  let V := H.powerset.filter fun U => ∃ f, Assign A B R f ∧ vacant A B f ∩ H = U
  have mem g (h : Assign A B R g) : vacant A B g ∩ H ∈ V :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,_,h,rfl⟩
  obtain ⟨g,hg⟩ := ok
  obtain ⟨U,hU,maximal⟩ := exists_max_image V card ⟨_,mem g hg⟩
  obtain ⟨f,hf,rfl⟩ := (mem_filter.mp hU).2
  exact ⟨f,hf,fun g h => maximal _ (mem g h)⟩

theorem Movable.step (m : Movable A B H R f X) (hf : Assign A B R f)
    (maximal : ∀ g, Assign A B R g → (vacant A B g ∩ H).card ≤ (vacant A B f ∩ H).card)
    {a : ℕ} (ha : a ∈ nbr A R X) (outside : f a ∉ X) :
    Movable A B H R f (insert (f a) X) := by
  obtain ⟨ha,b,hb,e⟩ := mem_nbr.mp ha
  obtain ⟨g,hg,free,keep,same⟩ := m.move _ hb
  obtain ⟨hg',free',keep'⟩ := hg.replace ha free e
  rw [same a ha outside] at free'
  let g' := Function.update g a b
  have sub : vacant A B f ∩ H ⊆ vacant A B g' := by
    intro y hy
    apply keep' _ (keep hy)
    intro eq
    exact (mem_sdiff.mp (m.inside hb)).2 (eq ▸ (mem_inter.mp hy).2)
  have hn : f a ∉ H := by
    intro h
    have smaller : vacant A B f ∩ H ⊂ vacant A B g' ∩ H := by
      refine ⟨fun y hy => mem_inter.mpr ⟨sub hy,(mem_inter.mp hy).2⟩,fun h' => ?_⟩
      exact (mem_vacant.mp (mem_inter.mp (h' (mem_inter.mpr ⟨free',h⟩))).1).2
        (mem_image_of_mem _ ha)
    exact (card_lt_card smaller).not_ge (maximal g' hg')
  refine ⟨insert_subset (mem_sdiff.mpr ⟨hf.maps a ha,hn⟩) m.inside,
    m.start.trans (subset_insert _ _),?_⟩
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · refine ⟨g',hg',free',sub,?_⟩
    intro i hi no
    have ne : i ≠ a := by rintro rfl; exact no (mem_insert_self ..)
    rw [show g' i = g i from Function.update_of_ne ne ..]
    exact same i hi (fun hm => no (mem_insert_of_mem hm))
  · obtain ⟨k,hk,hb,hp,hq⟩ := m.move _ hy
    exact ⟨k,hk,hb,hp,fun i hi h => hq i hi fun hm => h (mem_insert_of_mem hm)⟩

theorem exchange (ok : ∃ f, Assign A B R f) (H : Nodes) :
    ∃ f X, Assign A B R f ∧ X ⊆ B \ H ∧ vacant A B f \ H ⊆ X ∧
      ∀ a ∈ nbr A R X, f a ∈ X := by
  classical
  obtain ⟨f,hf,top⟩ := greatest ok H
  let V := B.powerset.filter (Movable A B H R f)
  have mem X (m : Movable A B H R f X) : X ∈ V :=
    mem_filter.mpr ⟨mem_powerset.mpr (m.inside.trans sdiff_subset),m⟩
  have init : Movable A B H R f (vacant A B f \ H) := by
    refine ⟨fun b hb => ?_,Subset.rfl,fun b hb =>
      ⟨f,hf,(mem_sdiff.mp hb).1,inter_subset_left,fun _ _ _ => rfl⟩⟩
    exact mem_sdiff.mpr ⟨vacant_sub (mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2⟩
  obtain ⟨X,hX,big⟩ := exists_max_image V card ⟨_,mem _ init⟩
  have m := (mem_filter.mp hX).2
  refine ⟨f,X,hf,m.inside,m.start,fun a ha => ?_⟩
  by_contra hn
  have ch := big _ (mem _ (m.step hf top ha hn))
  rw [card_insert_of_notMem hn] at ch
  omega

theorem split (h : Assign A B R f) (sub : J ⊆ B) :
    (vacant A B f ∩ J).card + (A.filter (fun i => f i ∈ J)).card = J.card := by
  have e : vacant A B f ∩ J = J \ A.image f := by
    ext b
    simp only [mem_inter,mem_vacant,mem_sdiff]
    exact ⟨fun ⟨⟨_,hn⟩,hj⟩ => ⟨hj,hn⟩,fun ⟨hj,hn⟩ => ⟨⟨sub hj,hn⟩,hj⟩⟩
  have i : A.image f ∩ J = (A.filter fun i => f i ∈ J).image f := by
    rw [← filter_mem_eq_inter,filter_image]
  rw [e,card_sdiff,i,card_image_of_injOn (h.inj.mono (filter_subset _ _))]
  apply Nat.sub_add_cancel
  exact card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2)
    (h.inj.mono (filter_subset _ _))

theorem few (ok : ∃ f, Assign A B R f) (hh : H ⊆ B) :
    ∃ f J, Assign A B R f ∧ J ⊆ H ∧
      (vacant A B f ∩ H).card + (nbr A R J).card = J.card := by
  obtain ⟨f,J,hf,inside,start,close⟩ := exchange ok (B \ H)
  have sub : J ⊆ H := by
    intro b hb
    obtain ⟨hy,no⟩ := mem_sdiff.mp (inside hb)
    exact by_contra fun hn => no (mem_sdiff.mpr ⟨hy,hn⟩)
  have e : vacant A B f ∩ H = vacant A B f ∩ J := by
    apply Subset.antisymm _ (inter_subset_inter_left sub)
    intro b hb
    exact mem_inter.mpr ⟨(mem_inter.mp hb).1,start (mem_sdiff.mpr
      ⟨(mem_inter.mp hb).1,fun hn => (mem_sdiff.mp hn).2 (mem_inter.mp hb).2⟩)⟩
  have g : nbr A R J = A.filter (fun i => f i ∈ J) := by
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨nbr_sub hi,close i hi⟩,fun hi =>
      mem_nbr.mpr ⟨(mem_filter.mp hi).1,_,(mem_filter.mp hi).2,hf.edge _ (mem_filter.mp hi).1⟩⟩
  refine ⟨f,J,hf,sub,?_⟩
  rw [e,g,hf.split (sub.trans hh)]

theorem many (ok : ∃ f, Assign A B R f) (hh : H ⊆ B) :
    ∃ f S J, Assign A B R f ∧ S ⊆ A ∧ H ⊆ J ∧ J ⊆ B ∧ Trapped B R S J ∧
      (vacant A B f ∩ H).card + S.card = J.card := by
  obtain ⟨f,X,hf,inside,start,close⟩ := exchange ok H
  let J := B \ X
  have sub : H ⊆ J := fun i hi => mem_sdiff.mpr
    ⟨hh hi,fun hx => (mem_sdiff.mp (inside hx)).2 hi⟩
  have e : vacant A B f ∩ H = vacant A B f ∩ J := by
    apply Subset.antisymm (inter_subset_inter_left sub)
    intro b hb
    obtain ⟨hv,hj⟩ := mem_inter.mp hb
    exact mem_inter.mpr ⟨hv,by_contra fun hn => (mem_sdiff.mp hj).2 (start (mem_sdiff.mpr ⟨hv,hn⟩))⟩
  refine ⟨f,A.filter (fun i => f i ∈ J),J,hf,filter_subset _ _,sub,sdiff_subset,?_,?_⟩
  · intro i hi b hb he
    exact mem_sdiff.mpr ⟨hb,fun hx => (mem_sdiff.mp (mem_filter.mp hi).2).2
      (close i (mem_nbr.mpr ⟨(mem_filter.mp hi).1,b,hx,he⟩))⟩
  · rw [e,hf.split (show J ⊆ B from sdiff_subset)]

end
end GM.Assign
