import Rank2.Internal.Tricolor

/-! Three colors cannot all span the vertex set without a rainbow. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {I : Type} {P Q R : I → I → Prop} {V S U : Set I} {i j k v : I}

theorem Tricolor.gallai [Finite I] (h : Tricolor P Q R V) (hv : V.Nontrivial)
    (hp : Spread P V) (hq : Spread Q V) (hr : Spread R V) : False := by
  induction V, Set.toFinite V using Set.Finite.induction_on with
  | empty => exact hv.not_subsingleton Set.subsingleton_empty
  | @insert x U hx _ ih =>
    obtain ⟨i,hi,hi',hp'⟩ := hp.neighbor (Set.mem_insert x U) hv
    obtain ⟨j,hj,hj',hq'⟩ := hq.neighbor (Set.mem_insert x U) hv
    have ha : i ∈ U := (Set.mem_insert_iff.mp hi).resolve_left hi'
    have hb : j ∈ U := (Set.mem_insert_iff.mp hj).resolve_left hj'
    have he : i ≠ j := by rintro rfl; exact h.pq _ (.inl rfl) _ hi hp' hq'
    exact ih (h.mono (Set.subset_insert x U)) ⟨i,ha,j,hb,he⟩
      (h.turn.deletion hx hq hr hp hv) (h.turn.turn.deletion hx hr hp hq hv)
      (h.deletion hx hp hq hr hv)

def Same (P : I → I → Prop) (V S : Set I) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ y ∈ V \ S, P i y → P j y

theorem Tricolor.same (h : Tricolor P Q R V) (hi : i ∈ V) :
    Same P V (group R V i) := by
  let S := group R V i
  have hs := group_sub R V i
  have he := group_stable R V i
  intro j hj k hk y hy hp
  let T := {x | x ∈ S ∧ P y x}
  have ht : T ⊆ V := fun _ hx => hs hx.1
  have he' : Stable R V T := by
    intro a ha b hb hr
    have hb' := he _ ha.1 _ hb hr
    exact ⟨hb',h.force hy.1 (hs ha.1) hb ha.2 hr
      (fun hg => he.outside hb' hy (h.r _ hy.1 _ hb hg))⟩
  have hg := group_trans (group_symm h.r hi hj) hk
  exact h.p _ hy.1 _ (hs hk)
    (hg.2 T ht ⟨hj,h.p _ (hs hj) _ hy.1 hp⟩ he').2

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K} {A : Set (Fin m)}

def Gray (W : Cells m K) (i j : Fin m) := ¬ Color W true i j ∧ ¬ Color W false i j

theorem Paint.three (h : Paint W A) :
    Tricolor (Color W true) (Color W false) (Gray W) A where
  p := fun _ _ _ _ => Color.rev
  q := fun _ _ _ _ => Color.rev
  r := fun _ _ _ _ e => ⟨fun t => e.1 t.rev,fun t => e.2 t.rev⟩
  pq := fun _ hi _ hj he => he.excludes (h.proper _ hi _ hj)
  qr := fun _ _ _ _ he hh => hh.2 he
  rp := fun _ _ _ _ he => he.1
  total := fun _ _ _ _ _ => by unfold Gray; tauto
  triangle := by
    intro i hi j hj k hk h₁ h₂ hg
    have he := h.sym hj hi hk h₁.rev h₂ (fun hc => hg.1 hc.rev)
    exact hg.2 (h₂.left he).rev

end Rank2.Internal.Star
