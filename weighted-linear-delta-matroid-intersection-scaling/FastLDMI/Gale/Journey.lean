import FastLDMI.Gale.Hub

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

inductive Journey (h : V → V) (B : Matrix V V K) :
    Finset V → List (Site V K) → Finset V → Prop
  | nil (t : Finset V) : Journey h B t [] t
  | cons {s X t L u} : Bright h B X → s = X.zone ∪ t →
      Cross B X.zone t X.normal (B X.pivot) → Journey h B t L u → Journey h B s (X :: L) u

namespace Journey

theorem step (a : Journey h B s (X :: L) u) :
    ∃ t, Bright h B X ∧ s = X.zone ∪ t ∧ Cross B X.zone t X.normal (B X.pivot) ∧
      Journey h B t L u := by
  cases a with
  | cons x k m n => exact ⟨_,x,k,m,n⟩

theorem last (a : Journey h B s [] u) : s = u := by cases a;rfl

theorem sub (a : Journey h B s L t) : t ⊆ s := by
  induction a with
  | nil => exact Subset.rfl
  | cons _ e _ _ ih => rw [e];exact ih.trans subset_union_right

theorem whole (a : Journey h B s L t) (k : Whole h s) : Whole h t := by
  induction a with
  | nil => exact k
  | @cons s X t _ _ x e m _ ih =>
    apply ih
    rw [show t = s \ X.zone from by
      rw [e,union_sdiff_cancel_left m.disjoint]]
    exact k.diff x.whole

theorem join (a : Journey h B s P t) (b : Journey h B t R u) :
    Journey h B s (P ++ R) u := by
  induction a with
  | nil => exact b
  | cons x e m _ ih => exact .cons x e m (ih b)

theorem split (a : Journey h B s (P ++ R) t) :
    ∃ u, Journey h B s P u ∧ Journey h B u R t := by
  induction P generalizing s with
  | nil => exact ⟨s,.nil _,a⟩
  | cons X P ih =>
    obtain ⟨_,x,e,m,n⟩ := a.step
    obtain ⟨v,l,r⟩ := ih n
    exact ⟨_,.cons x e m l,r⟩

theorem member (a : Journey h B s L t) (m : X ∈ L) :
    Bright h B X ∧ X.zone ⊆ s ∧ Disjoint X.zone t := by
  induction a with
  | nil => simp at m
  | cons x e c r ih =>
    rw [e]
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨x,subset_union_left,c.disjoint.mono_right r.sub⟩
    obtain ⟨k,l,z⟩ := ih n
    exact ⟨k,l.trans subset_union_right,z⟩

theorem lift (a : Journey h B s L t) (d : Disjoint s u)
    (p : ∀ X ∈ L, ∀ i ∈ X.zone, ∀ j ∈ u, B i j = X.normal i * B X.pivot j) :
    Journey h B (s ∪ u) L (t ∪ u) := by
  induction a with
  | nil => exact .nil _
  | @cons s X t L _ x e c r ih =>
    rw [e,disjoint_union_left] at d
    refine .cons x (by rw [e,union_assoc]) ⟨?_,?_⟩ (ih d.2 (fun _ m => p _ (.tail _ m)))
    · exact disjoint_union_right.mpr ⟨c.disjoint,d.1⟩
    intro i m j n
    rcases mem_union.mp n with z|z
    · exact c.entries _ m _ z
    exact p _ (.head _) _ m _ z

theorem zero (a : Journey h B s L t) (c : Cross B s u 0 0) :
    Journey h B (s ∪ u) L (t ∪ u) := by
  apply a.lift c.disjoint
  intro X m i n j p
  obtain ⟨k,z,_⟩ := a.member m
  simp [c.entries _ (z n) _ p,c.entries _ (z k.mem) _ p]

theorem finish (a : Journey h B s L ∅) (c : Cross B s u 0 0) :
    Journey h B (s ∪ u) L u := by simpa using a.zero c

end Journey

namespace sees
omit [DecidableEq V]

theorem flip (m : sees h B s f g) : sees h B s g f := by
  obtain ⟨q,k,w,v⟩ := m; exact ⟨q,k,w,test_swap.mp v⟩

theorem mono (m : sees h B s f g) (k : s ⊆ t) : sees h B t f g := by
  obtain ⟨q,r,w,v⟩ := m; exact ⟨_,r.trans k,w,v⟩

theorem nonzero (m : sees h B s f g) (n : ∀ i ∈ s, f i = 0) : False := by
  obtain ⟨q,k,_,w⟩ := m
  have v := w 0 1 0 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun i l => by simp [n i (k l)])
  exact one_ne_zero v.2.1

theorem indep (m : sees h B s f g) (c : K) (n : ∀ i ∈ s, f i = c * g i) : False := by
  obtain ⟨q,k,_,w⟩ := m
  have v := w 0 1 (-c) (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun i l => by simp [n i (k l)])
  exact one_ne_zero v.2.1

end sees

theorem separate (c : Cross B s t a b) (l : Calm h B s) (r : Calm h B t)
    (m : sees h B (s ∪ t) f g) :
    sees h B s f g ∨ sees h B t f g ∨
    (sees h B s a f ∧ sees h B t b g) ∨ (sees h B s a g ∧ sees h B t b f) := by
  obtain ⟨q,k,w,z⟩ := m
  have e : q ∩ s ∪ q ∩ t = q := by rw [← inter_union_distrib_left,inter_eq_left.mpr k]
  by_cases p : (q ∩ s).Nonempty
  · by_cases y : (q ∩ t).Nonempty
    · have x := w.meet l.fix l.whole
      have j := w.meet l.fix r.whole
      have d := l.broken inter_subset_right x p
      have u := r.broken inter_subset_right j y
      have v := c.restrict (u := q ∩ s) (v := q ∩ t) inter_subset_right inter_subset_right
      have n := (v.factor (u := f) (v := g) d u).mp (by rwa [e])
      rw [wedge_dot] at n
      by_cases k₁ : (f ⬝ᵥ echo B (q ∩ s) a) * (g ⬝ᵥ echo B (q ∩ t) b) ≠ 0
      · obtain ⟨m₁,m₂⟩ := mul_ne_zero_iff.mp k₁
        exact .inr (.inr (.inl ⟨⟨_,inter_subset_right,x,(d.signal _ _).mpr m₁⟩,
          _,inter_subset_right,j,(u.signal _ _).mpr m₂⟩))
      rw [not_not.mp k₁,zero_sub,neg_ne_zero] at n
      obtain ⟨m₁,m₂⟩ := mul_ne_zero_iff.mp n
      exact .inr (.inr (.inr ⟨⟨_,inter_subset_right,x,(d.signal _ _).mpr m₂⟩,
        _,inter_subset_right,j,(u.signal _ _).mpr m₁⟩))
    rw [not_nonempty_iff_eq_empty.mp y,union_empty] at e
    exact .inl ⟨q,inter_eq_left.mp e,w,z⟩
  rw [not_nonempty_iff_eq_empty.mp p,empty_union] at e
  exact .inr (.inl ⟨q,inter_eq_left.mp e,w,z⟩)



end
end FastLDMI.Gale
