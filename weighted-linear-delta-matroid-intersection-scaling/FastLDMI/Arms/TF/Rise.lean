import FastLDMI.Arms.TF.Priority

/-! # Replacing virtual transits by real selections -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

omit [Fintype I] in
theorem Virtual.rise (j : Virtual B v P a D) (p : Ready h B v d P) (u : Aligned P)
    (z : value f g D x y ≠ 0) :
    ∃ b E, Tape h B (sites P) (gather d b) E ∧ value f g E x y ≠ 0 ∧
      Beats b a ∧ ∃ E', Virtual B v P b E' := by
  induction j generalizing f g with
  | nil =>
    refine ⟨∅,[],?_,z,.refl _,[],.nil⟩
    rw [show gather d ∅ = ∅ by simp [gather]]
    exact .nil
  | skip _ ih =>
    obtain ⟨b,E,t,w,g,_,l⟩ := ih (fun _ m => p _ (.tail _ m)) u.cons.2 z
    exact ⟨b,E,.skip t,w,g,_,.skip l⟩
  | @take P a D X i m j ih =>
    obtain ⟨r,e⟩ := value_splice f g [] D (B X.site.pivot) x y
    simp only [List.nil_append] at e
    rw [e] at z
    have s := p X (.head _)
    obtain ⟨k,n,l,q⟩ := s.down _ m _ z
    rw [← e,value_cons] at q
    obtain ⟨b,E,t,w,h,_,c⟩ := ih (fun _ m => p _ (.tail _ m)) u.cons.2 q
    refine ⟨insert k b,⟨B X.site.pivot,echo B (d k) X.site.normal⟩ :: E,?_,?_,(lift m n l u j.available c.available h).1,_,.take n c⟩
    · rw [gather_insert]
      exact .pick (s.real _ n) t
    · rw [value_cons];exact w

omit [Fintype I] [LinearOrder I] in
theorem tape_part {P : List (Site V K)} (e : Tape h B P q D)
    (m : March h B s P t) : q ⊆ s \ t ∧ Whole h q := by
  induction e generalizing s with
  | nil => exact ⟨empty_subset _,fun _ n => by simp at n⟩
  | skip _ ih =>
    obtain ⟨_,_,rfl,_,j⟩ := m.step
    obtain ⟨k,l⟩ := ih j
    exact ⟨k.trans (sdiff_subset_sdiff subset_union_right Subset.rfl),l⟩
  | pick p _ ih =>
    obtain ⟨_,_,rfl,c,j⟩ := m.step
    obtain ⟨k,l⟩ := ih j
    refine ⟨union_subset ?_ (k.trans (sdiff_subset_sdiff subset_union_right Subset.rfl)),
      p.whole.join l⟩
    intro i n
    exact mem_sdiff.mpr ⟨mem_union_left _ (p.sub n),
      fun y => disjoint_left.mp c.disjoint (p.sub n) (j.sub y)⟩

end FastLDMI.Arms.TF
