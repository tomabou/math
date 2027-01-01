import FastLDMI.Blocking.RootFrame
import FastLDMI.Blocking.Tape

/-! Register all low endpoints from grade zero through the current
grade. Only the lower representative of each matched pair appears. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset

variable {U K : Type} [Field K] [DecidableEq U]
    {G : Records U K} {S X Y J Q : Finset U} {d k n m : ℕ} {i j : U}
    {s : Shape n} {a : s.Tape U} {w : Web K s} {f : Fin m → U}
    {P : s.Slice → Finset U}

structure Registered (G : Records U K) (S : Finset U) (k : ℕ) (a : s.Tape U) : Prop where
  cap : Names (s.lastKey a) (band G S k)
  size : s.size = (region G S k).card + (k+1)
  sub : ∀ x, s.printed a x ⊆ region G S k
  cover : ∀ X, X ⊆ region G S k → ∃ x, s.printed a x = X
  terminals : ∀ x, s.terminals x = (s.printed a x ∩ S).card

namespace Registered
variable (b : Frame G S d)
include b

theorem init (v : Names f (band G S 0)) :
    Registered (s:=.base m) G S 0 f := by
  have h : Names f S := b.start.1 ▸ v
  refine ⟨v,?_,?_,?_,?_⟩
  · rw [b.start.2,h.count]; rfl
  · rw [b.start.2]
    exact fun x => h.subset x
  · rw [b.start.2]
    exact fun _ e => h.lift e
  intro x
  rw [Shape.printed,inter_eq_left.mpr (h.subset x),card_image_of_injective _ h.inj]
  rfl

theorem next (r : Registered (s:=s) G S k a) (v : Names f (band G S (k+1))) :
    Registered (s:=s.step m) G S (k+1) (a,f) := by
  refine ⟨v,?_,?_,?_,?_⟩
  · rw [region_succ,card_union_of_disjoint (band_disjoint ..),v.count,Shape.size,r.size]
    omega
  · intro x
    rw [region_succ,Shape.printed]
    exact union_subset_union (r.sub _) (v.subset _)
  · intro X h
    rw [region_succ] at h
    obtain ⟨x,p⟩ := r.cover (X ∩ region G S k) inter_subset_right
    obtain ⟨y,q⟩ := v.lift (show X ∩ band G S (k+1) ⊆ band G S (k+1) from inter_subset_right)
    refine ⟨(x,y),?_⟩
    change s.printed a x ∪ y.image f = X
    rw [p,q,← inter_union_distrib_left,inter_eq_left.mpr h]
  intro x
  have p : Disjoint (x.2.image f) S := by
    exact disjoint_left.mpr fun i h => (b.step (v.subset _ h)).2.1
  change s.terminals x.1 = ((s.printed a x.1 ∪ x.2.image f) ∩ S).card
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp p,union_empty,r.terminals]

end Registered

end FastLDMI.Blocking.Root
